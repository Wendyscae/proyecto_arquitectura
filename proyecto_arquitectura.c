#ifndef F_CPU
#define F_CPU 16000000UL
#endif

#include <avr/io.h>
#include <avr/interrupt.h>
#include <avr/pgmspace.h>
#include <util/atomic.h>
#include <stdint.h>
#include <limits.h>
#include <string.h>

#define MAX_EXPR 80u
#define STACK_MAX 80u
#define RX_SIZE 128u

// ==========================================
// VARIABLES Y ESTRUCTURAS
// ==========================================

typedef enum {
    OK,
    SYNTAX,
    PAREN,
    INVALID,
    STACK_FULL,
    DIV_ZERO,
    RANGE
} Error;

typedef struct {
    int32_t number;
    char op;
} Token;

static Token rpn[MAX_EXPR];
static char ops[STACK_MAX];
static int32_t values[STACK_MAX];

static uint8_t nrpn, nop, nval;

static volatile uint8_t rx[RX_SIZE];
static volatile uint8_t head, tail, rx_fault;

static char line[MAX_EXPR + 1];

static uint8_t len, too_long, skip_lf, discard;
static volatile uint16_t timer_high;

// ==========================================
// CONFIGURACION UART
// ==========================================

static void uart_init(void)
{
    UCSR0B = 0;
    UCSR0A = 0;

    UBRR0H = 0;
    UBRR0L = 103;

    // Formato 8N1
    UCSR0C = (1 << UCSZ01) | (1 << UCSZ00);

    // Recepcion, transmision e interrupcion
    UCSR0B = (1 << RXEN0) | (1 << TXEN0) | (1 << RXCIE0);
}

// ==========================================
// INTERRUPCION DE RECEPCION UART
// ==========================================

ISR(USART_RX_vect)
{
    uint8_t status = UCSR0A;
    uint8_t c = UDR0;

    uint8_t next = (head + 1u) & (RX_SIZE - 1u);

    if (rx_fault ||
        (status & ((1 << FE0) | (1 << DOR0) | (1 << UPE0))) ||
        next == tail)
    {
        rx_fault = 1;
        return;
    }

    rx[head] = c;
    head = next;
}

// ==========================================
// TRANSMISION UART
// ==========================================

static void tx(char c)
{
    while (!(UCSR0A & (1 << UDRE0)))
    {
    }

    UDR0 = c;
}

static void tx_flash(PGM_P p)
{
    char c;

    while ((c = pgm_read_byte(p++)))
    {
        tx(c);
    }
}

#define SAY(s) tx_flash(PSTR(s))

static void tx_uint(uint32_t n)
{
    char digits[10];
    uint8_t k = 0;

    do
    {
        digits[k++] = (char)('0' + n % 10);
        n /= 10;

    } while (n);

    while (k)
    {
        tx(digits[--k]);
    }
}

static void tx_int(int32_t n)
{
    if (n < 0)
    {
        tx('-');
        tx_uint(0u - (uint32_t)n);
    }
    else
    {
        tx_uint((uint32_t)n);
    }
}

static void prompt(void)
{
    SAY("> ");
}

// ==========================================
// CONFIGURACION TIMER1
// ==========================================

ISR(TIMER1_OVF_vect)
{
    ++timer_high;
}

static void timer_start(void)
{
    ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
    {
        TCCR1A = 0;
        TCCR1B = 0;

        TCNT1 = 0;
        timer_high = 0;

        TIFR1 = (1 << TOV1);
        TIMSK1 = (1 << TOIE1);

        // Preescalador de 8
        TCCR1B = (1 << CS11);
    }
}

static uint32_t timer_stop(void)
{
    uint16_t hi, lo;

    ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
    {
        TCCR1B = 0;

        lo = TCNT1;
        hi = timer_high;

        if (TIFR1 & (1 << TOV1))
        {
            ++hi;
        }

        TIMSK1 = 0;
        TIFR1 = (1 << TOV1);
    }

    return ((uint32_t)hi << 16) | lo;
}

// ==========================================
// JERARQUIA DE OPERADORES
// ==========================================

static uint8_t precedence(char op)
{
    if (op == '~' || op == '#')
        return 3;

    if (op == '*' || op == '/')
        return 2;

    return 1;
}

// ==========================================
// MANEJO DE PILAS
// ==========================================

static Error emit(int32_t number, char op)
{
    if (nrpn == MAX_EXPR)
        return STACK_FULL;

    rpn[nrpn].number = number;
    rpn[nrpn].op = op;

    nrpn++;

    return OK;
}

static Error push_op(char op)
{
    if (nop == STACK_MAX)
        return STACK_FULL;

    ops[nop++] = op;

    return OK;
}

static Error pop_op(void)
{
    return emit(0, ops[--nop]);
}

static uint8_t space(char c)
{
    return c == ' ' || c == '\t';
}

// ==========================================
// ALGORITMO SHUNTING-YARD
// Conversion de expresion infija a RPN
// ==========================================

static Error to_rpn(const char *s)
{
    uint8_t need_operand = 1;
    Error e;

    nrpn = 0;
    nop = 0;

    while (*s)
    {
        char c = *s;

        // Ignorar espacios
        if (space(c))
        {
            ++s;
            continue;
        }

        // Procesar numeros enteros
        if (c >= '0' && c <= '9')
        {
            int32_t n = 0;

            if (!need_operand)
                return SYNTAX;

            do
            {
                int32_t d = *s++ - '0';

                if (n > (INT32_MAX - d) / 10)
                    return RANGE;

                n = n * 10 + d;

            } while (*s >= '0' && *s <= '9');

            e = emit(n, 0);

            if (e != OK)
                return e;

            need_operand = 0;

            continue;
        }

        // Parentesis de apertura
        if (c == '(')
        {
            if (!need_operand)
                return SYNTAX;

            e = push_op(c);

            if (e != OK)
                return e;
        }

        // Parentesis de cierre
        else if (c == ')')
        {
            uint8_t j = nop;

            while (j && ops[j - 1] != '(')
                --j;

            if (!j)
                return PAREN;

            if (need_operand)
                return SYNTAX;

            while (ops[nop - 1] != '(')
            {
                e = pop_op();

                if (e != OK)
                    return e;
            }

            --nop;

            need_operand = 0;
        }

        // Procesar operadores
        else if (c == '+' || c == '-' || c == '*' || c == '/')
        {
            if (need_operand)
            {
                // Operadores unarios
                if (c != '+' && c != '-')
                    return SYNTAX;

                e = push_op(c == '-' ? '~' : '#');

                if (e != OK)
                    return e;
            }
            else
            {
                while (nop && ops[nop - 1] != '(' && precedence(ops[nop - 1]) >= precedence(c))
                {
                    e = pop_op();

                    if (e != OK)
                        return e;
                }

                e = push_op(c);

                if (e != OK)
                    return e;

                need_operand = 1;
            }
        }
        else
        {
            return INVALID;
        }

        ++s;
    }

    // Verificar parentesis
    for (uint8_t j = 0; j < nop; ++j)
    {
        if (ops[j] == '(')
            return PAREN;
    }

    if (need_operand)
        return SYNTAX;

    // Vaciar pila de operadores
    while (nop)
    {
        e = pop_op();

        if (e != OK)
            return e;
    }

    return OK;
}

// ==========================================
// EVALUACION DE NOTACION RPN
// ==========================================

static Error eval_rpn(int32_t *result)
{
    nval = 0;

    for (uint8_t i = 0; i < nrpn; ++i)
    {
        Token t = rpn[i];

        int64_t r;

        // Guardar numero en la pila
        if (!t.op)
        {
            if (nval == STACK_MAX)
                return STACK_FULL;

            values[nval++] = t.number;

            continue;
        }

        // Operadores unarios
        if (t.op == '~' || t.op == '#')
        {
            if (!nval)
                return SYNTAX;

            r = t.op == '~'
                ? -(int64_t)values[nval - 1]
                : values[nval - 1];
        }

        // Operadores binarios
        else
        {
            if (nval < 2)
                return SYNTAX;

            int32_t b = values[--nval];
            int32_t a = values[nval - 1];

            switch (t.op)
            {
                case '+':
                    r = (int64_t)a + b;
                    break;

                case '-':
                    r = (int64_t)a - b;
                    break;

                case '*':
                    r = (int64_t)a * b;
                    break;

                case '/':

                    if (!b)
                        return DIV_ZERO;

                    if (a == INT32_MIN && b == -1)
                        return RANGE;

                    r = a / b;
                    break;

                default:
                    return INVALID;
            }
        }

        // Verificar desbordamiento numerico
        if (r < INT32_MIN || r > INT32_MAX)
            return RANGE;

        values[nval - 1] = (int32_t)r;
    }

    if (nval != 1)
        return SYNTAX;

    *result = values[0];

    return OK;
}

// ==========================================
// RESOLUCION DE EXPRESIONES
// ==========================================

static Error solve(const char *s, int32_t *result)
{
    Error e = to_rpn(s);

    if (e == OK)
        return eval_rpn(result);

    return e;
}

// ==========================================
// MENSAJES DE ERROR
// ==========================================

static void report_error(Error e)
{
    SAY("Error: ");

    switch (e)
    {
        case SYNTAX:
            SAY("Sintaxis incorrecta");
            break;

        case PAREN:
            SAY("Parentesis desbalanceados");
            break;

        case INVALID:
            SAY("Caracter invalido");
            break;

        case STACK_FULL:
            SAY("Desbordamiento de pila");
            break;

        case DIV_ZERO:
            SAY("Division por cero");
            break;

        case RANGE:
            SAY("Desbordamiento numerico");
            break;

        default:
            SAY("Desconocido");
            break;
    }

    SAY("\r\n");
}

// ==========================================
// PROCESAMIENTO DE COMANDOS Y EXPRESIONES
// ==========================================

static void process_line(void)
{
    line[len] = 0;

    char *s = line;

    while (space(*s))
        ++s;

    char *end = line + len;

    while (end > s && space(end[-1]))
        *--end = 0;

    // Verificar longitud
    if (too_long)
    {
        SAY("Error: Maximo 80 caracteres\r\n");
        return;
    }

    if (!*s)
        return;

    // Comando HELP
    if (!strcmp_P(s, PSTR("help")))
    {
        SAY("\r\n===== AYUDA =====\r\n");
        SAY("Operadores: + - * /\r\n");
        SAY("Uso de parentesis permitido\r\n");
        SAY("Numeros enteros de 32 bits\r\n");
        SAY("Division entera\r\n");
        SAY("Maximo: 80 caracteres\r\n");
        SAY("help: Mostrar ayuda\r\n");
        SAY("clear: Limpiar pantalla\r\n");
        SAY("=================\r\n");

        return;
    }

    // Comando CLEAR
    if (!strcmp_P(s, PSTR("clear")))
    {
        SAY("\x1b[2J\x1b[H");
        return;
    }

    int32_t result;

    // Iniciar medicion de tiempo
    timer_start();

    Error e = solve(s, &result);

    uint32_t ticks = timer_stop();

    // Mostrar resultado
    if (e == OK)
    {
        SAY("Resultado: ");
        tx_int(result);
        SAY("\r\n");
    }
    else
    {
        report_error(e);
    }

    // Mostrar tiempo de procesamiento
    SAY("Tiempo: ");

    tx_uint(ticks / 2);

    tx('.');

    tx(ticks & 1 ? '5' : '0');

    SAY(" us\r\n");
}

// ==========================================
// PROGRAMA PRINCIPAL
// ==========================================

int main(void)
{
    uart_init();

    // Habilitar interrupciones globales
    sei();

    SAY("\r\n");
    SAY("================================\r\n");
    SAY("     CALCULADORA ATmega328P     \r\n");
    SAY("================================\r\n");
    SAY("Escribe una expresion matematica\r\n");
    SAY("Escribe help para obtener ayuda\r\n");
    SAY("\r\n");

    prompt();

    while (1)
    {
        uint8_t fault;

        // Verificar errores del ring buffer
        ATOMIC_BLOCK(ATOMIC_RESTORESTATE)
        {
            fault = rx_fault;

            if (fault)
            {
                tail = head;
                rx_fault = 0;
            }
        }

        if (fault)
        {
            discard = 1;

            len = 0;
            too_long = 0;
            skip_lf = 0;

            SAY("\r\nError: Buffer RX lleno o fallo UART.\r\n");
            SAY("Pulsa Enter para continuar.\r\n");
        }

        // Esperar datos
        if (tail == head)
            continue;

        // Extraer dato del ring buffer
        uint8_t c = rx[tail];

        tail = (tail + 1u) & (RX_SIZE - 1u);

        // Evitar procesar dos veces CR y LF
        if (c == '\n' && skip_lf)
        {
            skip_lf = 0;
            continue;
        }

        skip_lf = 0;

        // Detectar Enter
        if (c == '\r' || c == '\n')
        {
            skip_lf = c == '\r';

            if (!discard)
                process_line();

            discard = 0;
            len = 0;
            too_long = 0;

            prompt();

            continue;
        }

        if (discard)
            continue;

        // Retroceso de caracteres
        if (c == 8 || c == 127)
        {
            if (!too_long && len)
                --len;

            continue;
        }

        if (c == 0)
            c = 1;

        // Guardar caracteres
        if (len < MAX_EXPR)
        {
            line[len++] = (char)c;
        }
        else
        {
            too_long = 1;
        }
    }

    return 0;
}
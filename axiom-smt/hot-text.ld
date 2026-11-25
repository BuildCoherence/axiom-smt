/* The SAT propagation function alone, 32 bytes into pages of its own, so neither it nor the code after it moves
   when the other changes size. */
SECTIONS
{
  .text.hot.propagate : ALIGN(4096) { . += 32; *(.text.hot.propagate) . = ALIGN(4096); }
}
INSERT BEFORE .text;

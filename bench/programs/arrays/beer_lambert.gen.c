/* The input of beer_lambert: 4,194,304 detector counts from 1 to 65535, little-endian u16, from a fixed
 * seed (a linear congruential generator), so that every run reads the same bytes. */
#include <stdint.h>
#include <stdio.h>

int main(void) {
    uint64_t s = 20261219;
    for (int i = 0; i < 4194304; i++) {
        s = s * 6364136223846793005u + 1442695040888963407u;
        uint16_t c = (uint16_t)(1 + (s >> 33) % 65535);
        putchar(c & 255);
        putchar(c >> 8);
    }
    return 0;
}

#include <stdint.h>
#include <stdio.h>
static uint32_t mix(uint32_t x) {
 x ^= x << 13;
 x ^= x >> 17;
 return x ^ (x << 5);
}
static uint32_t checksum(int d, int rounds) {
 uint32_t h = 0;
 for(unsigned r=0;r<rounds;r++){
 unsigned hist[256]={0};
 for(unsigned i=1;i<=(1u<<d);i++) hist[mix(mix(2654435761u*i+7+r))&255]++;
 for(unsigned j=0;j<256;j++) h=h*2654435761u ^ hist[j];
 }
 return h;
}
int main(void) {
 for(int d=20;d<=24;d++)printf("%d %u\n",d,checksum(d,1));
 printf("8 rounds %u\n",checksum(22,8));
}

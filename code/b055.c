// A055265, greedy: b(1)=1, b(n) = least unused positive integer with b(n-1)+b(n) prime.
// Usage: ./b055 N  -> writes b(0..N) as int64 to b.bin (b(0) unused). Naive scan, independent of a128.c.
#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long N=atol(v[1]),L=4*N+1000;char*cp=calloc(2*L,1);cp[0]=cp[1]=1;
for(long i=2;i*i<2*L;i++)if(!cp[i])for(long j=i*i;j<2*L;j+=i)cp[j]=1;
char*u=calloc(L,1);long*b=malloc(8*(N+2));b[1]=1;u[1]=1;
for(long n=2;n<=N;n++){long m=1;while(u[m]||cp[b[n-1]+m])m++;b[n]=m;u[m]=1;}
FILE*f=fopen("b.bin","wb");fwrite(b,8,N+1,f);fclose(f);}

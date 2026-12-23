// A128280, greedy: a(0)=0, a(n) = least unused number with a(n-1)+a(n) prime.
// Usage: ./a128 N  -> writes a(0..N) as int64 to a.bin and prints a(0..30).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
int main(int argc,char**argv){
  long N=atol(argv[1]); long LIM=4*N+1000;
  char *comp=calloc(2*LIM+10,1); comp[0]=comp[1]=1;
  for(long i=2;i*i<2*LIM+10;i++) if(!comp[i]) for(long j=i*i;j<2*LIM+10;j+=i) comp[j]=1;
  char *used=calloc(LIM,1); long *a=malloc(sizeof(long)*(N+1));
  long lo[2]={2,1}; // least unused number of each parity (0 is used)
  a[0]=0; used[0]=1;
  FILE*f=fopen("a.bin","wb");
  for(long n=1;n<=N;n++){
    long p=a[n-1]; int par = (n==1)?0:((p&1)^1); // n=1: a(0)=0, sum prime => m premier, smallest = 2
    long m;
    if(n==1){ m=2; }
    else { m=lo[par]; while(used[m]||comp[p+m]) m+=2; if(m>=LIM){fprintf(stderr,"LIM\n");return 1;} }
    a[n]=m; used[m]=1; while(used[lo[m&1]]) lo[m&1]+=2;
  }
  fwrite(a,sizeof(long),N+1,f); fclose(f);
  for(int i=0;i<=30;i++) printf("%ld ",a[i]); printf("\n");
  return 0;
}

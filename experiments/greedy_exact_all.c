// Exact B2 greedy on the circle: piecewise-parabolic minimisation, O(n) per step.
// usage: greedy_exact N x0 x1 ...   prints octave maxima of E_n
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static double B2(double t){ t -= floor(t); return t*t - t + 1.0/6.0; }
int main(int argc, char **argv){
  int N = atoi(argv[1]); int m = argc - 2;
  double *p = malloc(sizeof(double)*(N+2)), *A = malloc(sizeof(double)*(N+2));
  for(int i=0;i<m;i++){ p[i] = atof(argv[2+i]); p[i] -= floor(p[i]); }
  // sort seeds
  for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) if(p[j]<p[i]){double t=p[i];p[i]=p[j];p[j]=t;}
  for(int i=0;i<m;i++){ A[i]=0; for(int j=0;j<m;j++) A[i]+=B2(p[i]-p[j]); }
  double E=0; for(int i=0;i<m;i++) E+=A[i];
  int n=m; double octmax=-1e9, octsum=0; long octcnt=0; int oct=1; while((1<<oct) <= n) oct++;
  while(n < N){
    int best=-1; double bv=1e300, bs=0;
    for(int i=0;i<n;i++){
      int j=(i+1)%n; double g = (j? p[j]:p[0]+1.0) - p[i]; if(n==1) g=1.0;
      double a=A[i], b=A[j];
      double s = g/2 - (b-a)/(2.0*n*g); if(s<0) s=0; if(s>g) s=g;
      double v = a + (b-a)*s/g - n*s*(g-s);
      if(v < bv - 1e-15){ bv=v; best=i; bs=s; }
    }
    double z = p[best] + bs; z -= floor(z);
    E += 1.0/6.0 + 2.0*bv;
    for(int i=0;i<n;i++) A[i] += B2(p[i]-z);
    int pos=0; while(pos<n && p[pos]<z) pos++;
    memmove(p+pos+1,p+pos,sizeof(double)*(n-pos)); memmove(A+pos+1,A+pos,sizeof(double)*(n-pos));
    p[pos]=z; A[pos]=bv+1.0/6.0; n++;
    if(getenv("ALL")) printf("E %d %.9f\n", n, E); if(E>octmax) octmax=E; octsum+=E; octcnt++;
    if(n == (1<<oct)){ printf("%d %.6f %.6f\n", oct, octmax, octsum/octcnt); fflush(stdout); octmax=-1e9; octsum=0; octcnt=0; oct++; }
  }
  return 0;
}

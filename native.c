/* Independent integer enumeration and IEEE binary64 execution.
   Requires a C11 compiler with a signed 128-bit integer type. */
#include <assert.h>
#include <fenv.h>
#include <float.h>
#include <math.h>
#include <stdio.h>

typedef __int128 I;
static I N, V, G;
static long count, covered, hits;

/* Round num/den to precision p in integer units 1/V. */
static I rn(I num,I den) {
    if (num<0) return -rn(-num,den);
    if (num==0) return 0;
    assert(2*num>=N*den);
    I step=1;
    while (num>=N*den*step) step*=2;
    den*=step;
    I q=num/den, r=num%den;
    return step*(q+(2*r>den || (2*r==den && q%2)));
}
static I positive_step(I v) {
    I step=1;
    while (v>=N*step) step*=2;
    return step;
}
static I result(I s,I e,I a) {
    I r=rn(e+a,1), b=rn(r*V,2*s);
    /* The mathematical result equals s+b by FastTwoSum. */
    return s+b;
}

static void test(I x,I s,I e,I a,I A) {
    if (a==A && rn(x+a,1)!=x) return;
    I lo=result(s,e,a), hi=result(s,e,A);
    I X0=V+7*V/N-6*G, Z0=V+7*V/(2*N)-6*G;
    /* Enclose the whole interval, including non-format lows. */
    assert(lo>0 && lo<=hi);
    I lhs=hi*hi*X0, rhs=Z0*Z0*(x+a);
    assert(lhs<=rhs);
    I n2=N*N;
    assert(lo*lo*n2*n2 >= (x+A)*V*(n2-2)*(n2-2));
    if (lhs==rhs) {
        assert(a==A && x==V+6*V/N && a==V/N-6*G && hi==Z0);
        hits++;
    }
    if (a==A) count++;
    else covered++;
}

static void grid(int p) {
    N=(I)1<<p;
    V=4*N*N*N*N;
    G=V/(N*N);
    count=covered=hits=0;
    I s=V;
    for (I x=V;x<4*V;x+=positive_step(x)) {
        /* An odd square cannot equal a high word in u^2 units. */
        while ((s+V/N)*(s+V/N)<x*V) s+=2*V/N;
        assert((s-V/N)*(s-V/N)<x*V && x*V<(s+V/N)*(s+V/N));
        assert((s*s)%V==0);
        I e=x-s*s/V;
        assert(rn(e,1)==e);
        for (I v=G;v<=(x<2*V?V/N:2*V/N);v+=positive_step(v)) {
            test(x,s,e,v,v);
            test(x,s,e,-v,-v);
        }
        for (int k=-4;k<4;k++) test(x,s,e,k*G/4,(k+1)*G/4);
    }
    assert(hits==1 && covered==8*(long)N);
    printf("grid %d %ld %ld %ld\n",p,count,covered,hits);
}

int main(void) {
    _Static_assert(FLT_RADIX==2 && DBL_MANT_DIG==53,"need binary64");
    assert(fegetround()==FE_TONEAREST);
    for (int p=5;p<=8;p++) grid(p);
    double x,a;
    while (scanf("%la,%la",&x,&a)==2) {
        double s=sqrt(x),e=fma(-s,s,x),r=e+a,b=r/(2*s);
        double h=s+b,l=b-(h-s);
        printf("pair %a %a %a %a %a %a %a %a\n",x,a,s,e,r,b,h,l);
    }
}

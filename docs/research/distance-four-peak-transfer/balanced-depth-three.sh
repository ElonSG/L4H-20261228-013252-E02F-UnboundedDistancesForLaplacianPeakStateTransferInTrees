#!/bin/sh
set -eu

# Search the balanced depth-three family T(l,N,b) up to an inclusive order.
# Coefficients and divisibility tests below use only integers below 2^53.
limit=${1:-9300}
case "$limit" in
  ''|*[!0-9]*) exit 2 ;;
esac
[ "$limit" -le 10000 ] || exit 2
awk -v limit="$limit" '
function gcd(x,y,t) {
    while (y != 0) { t=x%y; x=y; y=t }
    return x
}
function integer_root(n, lo,hi,mid) {
    lo=0;
    hi=1;
    while (hi*hi<=n) hi*=2;
    while (hi-lo>1) {
        mid=int((lo+hi)/2);
        if (mid*mid<=n) lo=mid;
        else hi=mid;
    }
    return lo;
}
BEGIN {
    print "order l N b positive-poles gcd";
    for (l=1; 1+3*l<=limit; l++) {
        for (k=1; 1+l*(1+2*k)<=limit; k++) {
            for (b=1; (n=1+l*(1+k+b*k))<=limit; b++) {
                trees++;
                sum=3+l+k+b;
                sym2=3+k+l*(2+k)+b*(1+l+k);
                for (x=1; x*x*x<n && x*3<sum; x++) {
                    if (n%x != 0 || x*x*x-sum*x*x+sym2*x-n != 0) continue;
                    yz=n/x;
                    yzsum=sum-x;
                    discriminant=yzsum*yzsum-4*yz;
                    if (discriminant<=0) continue;
                    root=integer_root(discriminant);
                    if (root*root!=discriminant || (yzsum-root)%2!=0) continue;
                    y=(yzsum-root)/2;
                    z=(yzsum+root)/2;
                    if (!(x<y && y<z)) continue;
                    splitCount++;
                    g=gcd(gcd(x,y),z);
                    if ((x/g)%2==1 && (y/g)%2==0 && (z/g)%2==1) {
                        print n,l,k,b,x "," y "," z,g;
                        matches++;
                    }
                }
            }
        }
    }
    printf "examined=%d integral-support=%d peaks=%d stop=order-limit\n",trees,splitCount,matches;
}' </dev/null

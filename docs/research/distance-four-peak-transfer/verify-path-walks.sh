#!/bin/sh
set -eu

# A depth-three root/leaf control from Osborne–Houck Proposition 3.12,
# and a distance-four control with a non-leaf off-path component.
awk '
function add(a,b) {
    edgeCount++;
    left[edgeCount]=a;
    right[edgeCount]=b;
    degree[a]++;
    degree[b]++;
}
function powers(n,u,v,kmax, i,k,j) {
    for (i=0; i<n; i++) x[i]=0;
    x[u]=1;
    printf "walks:";
    for (k=0; k<=kmax; k++) {
        printf " %d", x[v];
        for (i=0; i<n; i++) y[i]=degree[i]*x[i];
        for (j=1; j<=edgeCount; j++) {
            y[left[j]]-=x[right[j]];
            y[right[j]]-=x[left[j]];
        }
        for (i=0; i<n; i++) x[i]=y[i];
    }
    print "";
}
BEGIN {
    n=1;
    for (a=1; a<=17; a++) {
        u=n++; add(0,u);
        for (b=1; b<=26; b++) {
            v=n++; add(u,v);
            for (c=1; c<=20; c++) {
                w=n++; add(v,w);
            }
        }
    }
    printf "balanced control n=%d path=%d,%d,%d,%d\n",n,degree[0],degree[u],degree[v],degree[w];
    powers(n,0,w,6);
    for (i=0; i<n; i++) degree[i]=0;
    edgeCount=0;
    add(0,1); add(1,2); add(2,3); add(3,4);
    add(0,5); add(1,6); add(1,7); add(2,8); add(8,9); add(4,10);
    printf "distance-four control n=11 path=%d,%d,%d,%d,%d\n",degree[0],degree[1],degree[2],degree[3],degree[4];
    powers(11,0,4,7);
}' </dev/null

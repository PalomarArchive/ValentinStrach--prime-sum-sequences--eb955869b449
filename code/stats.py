import numpy as np, math
a=np.fromfile('a.bin',dtype=np.int64); N=len(a)-1
n=np.arange(N+1); e=a-n; ae=np.abs(e)
# records
cm=np.maximum.accumulate(ae)
print("N  max|e|  (lnN)^2  ratio  argmax")
for k in range(2,9):
    M=10**k; m=cm[M]; i=int(np.argmax(ae[:M+1]))
    print(M,m,round(math.log(M)**2,1),round(m/math.log(M)**2,3),i,e[i])
# prime gaps up to 2N
L=2*N+10
s=np.ones(L,bool); s[:2]=False
for i in range(2,int(L**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]; g=np.diff(P)
print("gap lower bound")
for k in range(2,9):
    M=10**k; idx=P[1:]<=2*M; G=g[idx].max()
    print(M,"maxgap(2N)=",G,"bound ceil((G-2)/4)=",math.ceil((G-2)/4),"max|e|=",cm[M])
# fractions
for B in [1,3,5,11,21,41]:
    for k in [6,8]:
        M=10**k; print("B",B,"N",M,"frac |e|>B",round(float((ae[1:M+1]>B).mean()),4))
for k in range(3,9):
    M=10**k; print(M,"count |e|=1:",int((ae[1:M+1]==1).sum()), "mean|e|",round(float(ae[1:M+1].mean()),2),"median",float(np.median(ae[1:M+1])))
# record list
rec=[];best=-1
for i in np.nonzero(ae[1:]> -1)[0][:0]: pass
idx=np.nonzero(ae==cm)[0]
# new records only
r=[];b=-1
for i in idx:
    if ae[i]>b: r.append((int(i),int(e[i]))); b=ae[i]
print("records:",len(r)); print(r[-25:])

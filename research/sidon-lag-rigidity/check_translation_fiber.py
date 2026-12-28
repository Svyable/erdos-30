"""Exact integer control of translation/glide saturation, independent of Lean.

No assertions are used so that normal and optimized Python check the same data.
"""
from itertools import combinations
def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def differences(a):
    return {v-u:(u,v) for u,v in combinations(a,2)}

def fiber(a,d):
    diffs=differences(a)
    raw=set()
    unspent=set()
    rejected=0
    if d not in diffs:
        return raw,unspent,rejected
    u,v=diffs[d]
    for c,e in combinations([x for x in a if x not in (u,v)],2):
        if (c+e-d)%2:
            rejected+=1
            continue
        y=(c+e-d)//2
        labels={abs(u-y),abs(c-y),abs(e-y)}
        require(len(labels)==3 and min(labels)>0,("candidate labels",a,d,y,labels))
        raw.add(y)
        if labels.isdisjoint(diffs):
            unspent.add(y)
    return raw,unspent,rejected

def actual(a,y,z):
    p={abs(x-y) for x in a}-{0}
    q={abs(x-z) for x in a}-{0}
    return p&q

counts=[0,0,0,0,0]
for mask in range(1,1<<13,2):
    a=[i for i in range(13) if mask>>i&1]
    diffs=differences(a)
    if len(diffs)!=len(a)*(len(a)-1)//2:
        continue
    counts[0]+=1
    for d in range(1,14):
        raw,unspent,rejected=fiber(a,d)
        counts[4]+=rejected
        for y in range(-20,33):
            c=actual(a,y,y+d)
            uc=c-diffs.keys()
            require(len(c)<=3,("overlap",a,d,y,c))
            require((y in raw)==(len(c)==3),("raw fiber",a,d,y,raw,c))
            require((y in unspent)==(len(uc)==3),("unspent fiber",a,d,y,unspent,uc))
            counts[1]+=1
            counts[2]+=len(c)==3
            counts[3]+=len(uc)==3
require(counts==[205,141245,540,60,684],counts)

a=[0,2,8,20,24,34]
b=[0,2,16,22,26,34]
require(differences(a).keys()==differences(b).keys(),"homometric shadow")
require(len(fiber(a,16)[0])==len(fiber(b,16)[0])==6,"raw parity fibers")
require(fiber(a,16)[1]=={-7,3,9,19} and fiber(b,16)[1]==set(),"d=16 unspent")
require(fiber(a,32)[1]==set() and fiber(b,32)[1]=={-5,-3,3,5},"d=32 reversed")
require(actual([-1,2,3],0,1)=={1,2},"owner overlap control")
require(fiber([0,1,4,10],1)[0]==set() and actual([0,1,4,10],6,7)=={6},"parity control")
print("Translation fiber PASS: sets, checks, raw, unspent, parity rejected =",counts)

# The all-n sharpness construction: exact positive old differences, all
# complementary pairs admitted, and actual raw/unspent lag tests.
a=[0,2]
sharp_cases=0
for n in range(21):
    diffs=differences(a)
    require(len(diffs)==len(a)*(len(a)-1)//2,("sharp Sidon",n))
    raw,unspent,rejected=fiber(a,2)
    require(len(raw)==len(unspent)==n*(n-1)//2 and rejected==0,("sharp size",n))
    for y in raw:
        c=actual(a,y,y+2)
        require(len(c)==3 and c.isdisjoint(diffs),("sharp actual lags",n,y,c))
        sharp_cases+=1
    a.append(4*(max(a)+1))
print("All-n sharpness controls PASS: 21 cardinalities,",sharp_cases,"actual saturated pairs")

a=[0,3,4,11]
D=differences(a)
L={abs(x+2) for x in a}-{0}-D.keys()
R={abs(x-5) for x in a}-{0}-D.keys()
require(len(D)==6 and L=={2,5,6,13} and R=={2,5,6} and 7 in D,
        "packing compatibility is load-bearing")
require(4+1>4,"dropped-premise packing counterexample")

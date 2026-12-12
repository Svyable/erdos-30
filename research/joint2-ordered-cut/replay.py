from itertools import combinations

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def rows(A):
    return set(combinations(A, 2))

def sidon(A):
    gaps = [y-x for x,y in combinations(A, 2)]
    return len(gaps) == len(set(gaps))

def visible(P, s, W):
    return {(x,y) for x,y in P if s <= x and y <= s+W}

def cut(P, anchors, W):
    windows = [visible(P,s,W) for s in anchors]
    mass = sum(map(len,windows))
    overlap = sum(len(a&b) for a,b in zip(windows,windows[1:]))
    union = len(set().union(*windows))
    return mass, overlap, union

def old_budget(anchors, W, spent):
    return sum(max((sum(s <= t <= s+W-d for t in anchors) for s in anchors),default=0)
               for d in range(1,W+1) if d not in spent)

def main():
    count = sets = better = worse = 0
    example = None
    for mask in range(1<<12):
        A = tuple(i for i in range(12) if mask>>i&1)
        if not sidon(A):
            continue
        sets += 1
        L = A[:1]; R = A[-1:] if len(A)>1 else (); M = set(A)-set(L)-set(R)
        for W in range(12):
            spent = {y-x for U in (L,R) for x,y in combinations(U,2) if y-x<=W}
            P = {(x,y) for x,y in rows(A) if y-x<=W and (x in M or y in M)}
            if len(A)>=4:
                L,R = A[:2],A[-2:]; M=set(A)-set(L)-set(R)
                spent={y-x for U in (L,R) for x,y in combinations(U,2) if y-x<=W}
                P={(x,y) for x,y in rows(A) if y-x<=W and (x in M or y in M)}
            for anchors in (tuple(range(0,12,3)), A, tuple(sorted(set(L)|{r-W for r in R}))):
                mass,overlap,union=cut(P,anchors,W)
                require(mass==union+overlap,('identity',A,W,anchors))
                require(union<=W-len(spent),('lag budget',A,W,anchors))
                old=old_budget(anchors,W,spent)
                new=W-len(spent)+overlap
                require(mass<=old and mass<=new,('two budgets',A,W,anchors))
                if new<old:
                    better+=1
                    if example is None and mass>0 and overlap>0: example=(A,W,anchors,mass,overlap,new,old)
                elif new>old: worse+=1
                count+=1
    require(cut({(1,2)},(0,10,1),2)==(2,0,1),'unsorted falsifier')
    require(cut({(1,2)},(0,0,1),2)==(3,2,1),'duplicate boundary')
    require(cut(set(),(),0)==(0,0,0),'empty boundary')
    require(cut({(0,1),(10,11),(20,21)},(0,10,20),2)==(3,0,3),'non-Sidon falsifier')
    require(cut(rows((0,1,3)),(0,1),3)==(4,1,3),'sharp Sidon control')
    print(f'PASS {sets} Sidon sets, {count} exact cuts; new tighter {better}, old tighter {worse}; example {example}')

if __name__ == '__main__': main()

// Exact finite check for the reflected-sum wedge ledger.
const requireThat = (p, what) => { if (!p) throw Error(what); };
const intervalsOverlap = (M, h, z) => Math.max(0, h - Math.abs(z - M));
let configurations = 0, wedgePairs = 0, ownerChecks = 0, excludedGapChecks = 0;
for (let N = 1; N <= 11; ++N) {
 for (let mask = 0; mask < (1 << N); ++mask) {
  const A = Array.from({length: N}, (_, i) => i).filter(i => mask >> i & 1);
  const D = new Map();
  let sidon = true;
  for (const u of A) for (const v of A) if (u < v) {
   if (D.has(v-u)) sidon = false;
   D.set(v-u, [u,v]);
  }
  if (!sidon) continue;
  for (let m = 0; m < (1 << A.length); ++m) {
   const B = A.filter((_,i) => m >> i & 1), bs = new Set(B);
   for (const [M,h] of [[N-1,3],[N,5],[N+1,8]]) {
    for (const filter of [()=>true,s=>s%2===0,s=>s%3!==1]) {
     const S = s => intervalsOverlap(M,h,s)>0 && filter(s);
     const wedges = new Map();
     let edges=0, count=0;
     for (const x of B) {
      const nb = B.filter(u => u !== x && S(u+x));
      edges += nb.length;
      count += nb.length*(nb.length-1)/2;
      for (const u of nb) for (const v of nb) if (u<v) {
       const d=v-u, s=x+u;
       if(!wedges.has(d))wedges.set(d,new Set());
       requireThat(!wedges.get(d).has(s),'uniqueness of wedge from slot and span');
       wedges.get(d).add(s); wedgePairs++;
      }
     }
     requireThat(edges%2===0 && count>=edges-B.length,'convex lower bound');
     requireThat(count===[...wedges.values()].reduce((v,s)=>v+s.size,0),'degree and slot ledger');
     for (let d=1;d<N;d++) {
      const actual=wedges.get(d)??new Set(),pair=D.get(d);
      const expected=new Set();
      if(pair && pair.every(u=>bs.has(u))) {
       const [u,v]=pair;
       for(const x of B) if(x!==u&&x!==v&&S(x+u)&&S(x+v))expected.add(x+u);
      } else if(pair) { requireThat(actual.size===0,'endpoint gap exclusion');excludedGapChecks++; }
      requireThat(actual.size===expected.size && [...actual].every(s=>expected.has(s)),'translated ownership');
      ownerChecks++;
     }
     configurations++;
    }
   }
  }
 }
}
console.log({configurations,wedgePairs,ownerChecks,excludedGapChecks});

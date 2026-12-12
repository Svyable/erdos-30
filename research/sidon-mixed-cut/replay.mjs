function replay(){
  const fail=(c,m)=>{if(!c)throw Error(m)};
  const seq=(a,b)=>Array.from({length:Math.max(0,b-a+1)},(_,i)=>a+i);
  const pairs=a=>a.flatMap((x,i)=>a.slice(i+1).map(y=>[x,y]));
  const sum=a=>a.reduce((s,x)=>s+x,0);
  function audit(A,L,R,M,S,W,lo,hi,filter,r){
    const D=seq(1,W).filter(d=>![...pairs(L),...pairs(R)].some(([x,y])=>y-x===d));
    const U=D.filter(filter);
    const T=seq(2*lo+1,2*hi-1).filter(s=>!A.includes(s/2));
    const compat=(d,s)=>(s-d)%2===0&&2*lo<=s-d&&s+d<=2*hi&&(M.includes((s-d)/2)||M.includes((s+d)/2));
    const V=T.filter(s=>U.some(d=>compat(d,s)));
    const alpha=d=>Math.max(0,...S.map(t=>S.filter(u=>t<=u&&u<=t+W-d).length));
    const beta=s=>S.filter(t=>2*t+r<=s&&s+r<=2*(t+W)).length;
    const P=pairs(A).filter(([x,y])=>y-x<=W&&(M.includes(x)||M.includes(y)));
    const J=sum(P.map(([x,y])=>S.filter(t=>t<=x&&y<=t+W).length));
    const old=sum(D.map(alpha));
    const B=sum(D.filter(d=>!U.includes(d)).map(alpha))+sum(V.map(beta));
    fail(U.every(d=>r<=d),'threshold');
    fail(J<=B,'mixed budget');
    fail(J<=old,'old budget');
    fail(U.length!==0||B===old,'empty cut');
    for(const [x,y] of P){
      fail(D.includes(y-x),'unspent lag');
      fail(!U.includes(y-x)||V.includes(x+y),'sum neighbor');
    }
    return {J,old,B};
  }
  let sets=0,cases=0,gains=0,strict=0;
  for(let mask=0;mask<1024;mask++){
    const A=seq(0,9).filter(a=>mask&(1<<a));
    const dif=pairs(A).map(([x,y])=>y-x);
    if(new Set(dif).size!==dif.length)continue;
    sets++;
    if(A.length<2)continue;
    const lo=A[0],hi=A.at(-1),L=[lo],R=[hi],M=A.slice(1,-1);
    for(let W=0;W<=hi-lo+2;W++){
      for(const S of [[...new Set([lo,hi-W])],A]){
        for(let r=1;r<=W+1;r++){
          for(const predicate of [d=>d>=r,d=>d>=r&&d%2===0]){
            const a=audit(A,L,R,M,S,W,lo,hi,predicate,r);
            cases++;if(a.B<a.old)gains++;if(a.J>0&&a.B<a.old)strict++;
          }
        }
      }
    }
  }
  const witness=audit([0,1,3],[0],[3],[1],[0],3,0,3,d=>d>=2,2);
  fail(witness.J===2&&witness.old===3&&witness.B===2,'strict actual control');
  fail(new Set(pairs([0,1,2]).map(([x,y])=>y-x)).size!==3,'progression falsifier');
  const boundary=audit([0,1,3],[0],[3],[1],[],0,0,3,()=>false,1);
  fail(boundary.J===0&&boundary.B===0&&boundary.old===0,'empty boundary');
  return {sets,cases,gains,strict,witness,boundary};
}
console.log(JSON.stringify(replay()));

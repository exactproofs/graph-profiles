// Exact finite checks for the manuscript.
// Each representative is weighted by its number of labellings.
// A graph is an array of adjacency masks. Only orders up to nine are used.
function smallCounts() {
  const size=new Uint8Array(512);
  for(let i=1;i<512;i++) size[i]=1+size[i&(i-1)];
  const bit=i=>1<<i;
  const first=t=>31-Math.clz32(t&-t);
  const indices=n=>Array.from({length:n},(_,i)=>i);
  function label(G,i) {
    // Every isomorphism preserves degree and the multiset of neighbour degrees.
    let a=[];
    for(let b=G[i];b;b&=b-1) a.push(size[G[first(b)]]);
    return String(a.length)+':'+a.sort().join('');
  }
  function same(A,B,all=false) {
    let aut=0;
    const n=A.G.length,used=Array(n).fill(false),f=Array(n);
    const candidates=A.L.map(x=>indices(n).filter(i=>B.L[i]===x));
    const order=indices(n).sort((i,j)=>candidates[i].length-candidates[j].length);
    function extend(k) {
      if(k===n) { aut++; return !all; }
      const i=order[k];
      attempt: for(const j of candidates[i]) {
        if(used[j]) continue;
        for(let l=0;l<k;l++) {
          const u=order[l];
          if(((A.G[i]>>u)&1)!==((B.G[j]>>f[u])&1)) continue attempt;
        }
        f[i]=j; used[j]=true;
        if(extend(k+1)) return true;
        used[j]=false;
      }
      return false;
    }
    extend(0); return aut;
  }
  function step(reps) {
    const next=[], buckets=new Map(), n=reps[0].length;
    for(const g of reps) for(let m=0;m<bit(n);m++) {
      const G=g.map((v,i)=>v|(((m>>i)&1)<<n)); G.push(m);
      const L=indices(n+1).map(i=>label(G,i)),k=L.slice().sort().join('/');
      if(!buckets.has(k)) buckets.set(k,[]);
      const bucket=buckets.get(k), H={G,L};
      if(bucket.some(B=>same(B,H))) continue;
      bucket.push(H); next.push(G);
    }
    return next;
  }
  // C[d][S] counts d-cliques of G in S. Split by the lowest vertex.
  function table(G) {
    const C=Array.from({length:7},()=>new Uint16Array(bit(G.length)));
    C[0].fill(1);
    for(let S=1;S<bit(G.length);S++) {
      const v=first(S),T=S&(S-1);
      for(let d=1;d<=6;d++) C[d][S]=C[d][T]+C[d-1][T&G[v]];
    }
    return C;
  }
  function labellings(G) {
    const A={G,L:indices(G.length).map(i=>label(G,i))};
    const ans=indices(G.length).reduce((a,i)=>a*(i+1),1)/same(A,A,true);
    if(!Number.isSafeInteger(ans)) throw new Error('orbit');
    return ans;
  }
  function binom(n,k) {
    if(k<0 || k>n) return 0;
    let a=1;
    for(let i=1;i<=k;i++) a=a*(n+1-i)/i;
    return a;
  }
  const output=[];
  let reps=[[]];
  for(let n=1;n<=9;n++) {
    // Try all neighbourhoods of the last vertex. No isomorphism test at n=9.
    if(n>=3) {
      const ds=[3,4,5,6],all=bit(n-1)-1;
      const rows=ds.map(()=>Array.from({length:n*(n-1)/2+1},()=>new Set()));
      const l=n*(n-1)/2,count=Array(l+1).fill(0);
      const moment=ds.map(()=>Array(l+1).fill(0));
      for(const G of reps) {
        const mult=labellings(G);
        const C=table(G);
        for(let S=0;S<=all;S++) {
          const e=C[2][all]+size[S];
          count[e]+=mult;
          for(let j=0;j<ds.length;j++) {
            const d=ds[j];
            const x=C[d][all]+C[d-1][S];
            rows[j][e].add(x); moment[j][e]+=mult*x;
          }
        }
      }
      // Labelled graphs and marked cliques have independent closed counts.
      for(let e=0;e<=l;e++) {
        if(count[e]!==binom(l,e)) throw new Error('edge row');
        for(let j=0;j<ds.length;j++) {
          const d=ds[j],k=d*(d-1)/2;
          const expect=binom(n,d)*binom(l-k,e-k);
          if(moment[j][e]!==expect || !Number.isSafeInteger(expect)) throw new Error('first moment');
        }
      }
      const M=rows.map(R=>R.reduce((a,S)=>a+S.size,0));
      const F=rows.map(R=>R.reduce((a,S)=>a+Math.max(...S)-Math.min(...S)+1,0));
      let tests=0
      for(const d of ds) for(let a=d;a<=n-2;a++) for(let r=d-1;r<a;r++) {
        const p=d-2, e=binom(a,2)+r
        const u=binom(a,d)+binom(r,d-1), A=binom(r-1,p)
        const D=r===a-1?A:r===a-2?binom(a-3,p-1):binom(a-2,p)-binom(r,p)
        const row=[...rows[d-3][e]].sort((x,y)=>y-x)
        if(row[0]!==u || row[1]!==u-Math.min(A,D))throw new Error(JSON.stringify({n,d,e,row}))
        tests++
      }
      const ordered=z=>[...z].sort((a,b)=>a-b)
      const plot=n===9?rows[0].map(ordered):undefined
      const demo=n===7?ordered(rows[2][18]):undefined
      output.push({tests,plot,demo,n,labelled:count.reduce((a,b)=>a+b),parents:reps.length,extensions:reps.length*(all+1),M,F});
    }
    if(n<9) reps=step(reps);
  }
  return output;
}

console.log(JSON.stringify(smallCounts(),null,2));


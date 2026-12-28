// Standalone JS, no external data. Coverage by deletion of a minimum-degree vertex.
function enumerate10(){
  const pop=new Uint8Array(256);
  for(let m=1;m<256;m++)pop[m]=pop[m>>1]+(m&1);
  function canonical(g){
    const n=g.length, degrees=g.map(m=>pop[m]);
    // Degree first, then the multiset of neighbour degrees. Equal codes encode identical adjacency tables.
    const color=g.map((m,i)=>{
      let q=0;
      for(let j=0;j<n;j++)if(m&(1<<j))q+=16**degrees[j];
      return 2**36 * degrees[i] + q;
    });
    const vs=g.map((_,i)=>i).sort((a,b)=>color[a]-color[b]);
    let best=Infinity;
    function rec(i,code){
      if(i===n){if(code<best)best=code;return}
      for(let j=i;j<n && color[vs[j]]===color[vs[i]];j++){
        let y=vs[j];vs[j]=vs[i];vs[i]=y;
        let z=code;
        for(let l=0;l<i;l++)z=2*z+((g[y]>>vs[l])&1);
        rec(i+1,z);
        vs[i]=vs[j];vs[j]=y;
      }
    }
    rec(0,0);
    return best;
  }
  function minExtension(g,m){
    for(let i=0;i<g.length;i++) if(pop[m]>pop[g[i]]+((m>>i)&1))return false;
    return true;
  }
  let reps=[[]],orders=[1];
  for(let n=0;n<8;n++){
    let map=new Map();
    for(let g of reps)for(let m=0;m<1<<n;m++){
      if(!minExtension(g,m))continue;
      let h=g.map((a,i)=>a|(((m>>i)&1)<<n));h.push(m);
      map.set(canonical(h),h)
    }
    reps=Array.from(map.values());orders.push(reps.length);
  }
  if(String(orders)!=='1,1,2,4,11,34,156,1044,12346')throw Error('representatives');
  const sets=Array.from({length:5},()=>Array.from({length:46},()=>new Uint8Array(253)));
  let extensions=0;
  let subt=Array.from({length:8},()=>new Uint16Array(256));
  subt[1].set(pop);
  const bySize=Array.from({length:9},(_,i)=>Array.from({length:256},(_,j)=>j).filter(m=>pop[m]<=i));
  for(let g of reps){
    for(let m=1;m<256;m++){
      const i=31-Math.clz32(m),r=m^(1<<i),s=r&g[i];
      for(let d=2;d<=7;d++)subt[d][m]=subt[d][r]+subt[d-1][s];
    }
    for(let x=0;x<256;x++){
      if(!minExtension(g,x))continue;
      let ex=subt[2][255]+pop[x];
      for(let v=0;v<=1;v++){
        // y is minimum in the full graph, so |T|+v <= |S|+v.
        for(let y of bySize[pop[x]]){
          const deg=pop[y]+v;
          let ok=true;
          for(let i=0;i<8;i++){
            if(deg>pop[g[i]]+((x>>i)&1)+((y>>i)&1)){ok=false;break}
          }
          if(!ok)continue;
          extensions++;
          let E=ex+deg;
          for(let d=3;d<=7;d++){
            let c=subt[d][255]+subt[d-1][x]+subt[d-1][y]+v*subt[d-2][x&y];
            sets[d-3][E][c]=1;
          }
        }
      }
    }
  }
  function B(n,k){let q=1;for(let i=1;i<=k;i++)q=q*(n-i+1)/i;return q}
  return {orders,extensions,byOrder:sets.map((rows,i)=>{
    const d=i+3, k=d-1;
    let M=0,F=0,upper=0,lower=0,checked=[];
    const values=rows.map((S,E)=>{
      let q=[];
      for(let z=0;z<S.length;z++)if(S[z])q.push(z);
      let a=1;while(B(a+1,2)<=E)a++;
      let r=E-B(a,2),A=q.at(-1),U=B(a,d)+B(r,k);
      if(U!==A)throw Error('maximum '+[d,E,U,A]);
      M+=q.length; F+=A-q[0]+1;
      if(q.length>1){upper+=A-q.at(-2)-1;lower+=q[1]-q[0]-1}
      if(a+2<=10 && r>=k){
        let first=B(r-1,k-1);
        let alt=r+1===a?first:B(a-2,k-1)-B(r+2===a?r-1:r,k-1);
        const delta=Math.min(first,alt);
        if(q.at(-2)!==U-delta)throw Error('runner '+[d,a,r,q.at(-2),U-delta]);
        checked.push({a,r,E,U,runner:q.at(-2),delta});
      }
      return q;
    });
    return {d,M,F,H:F-M,upper,lower,checked,values};
  })};
}

console.log(JSON.stringify(enumerate10(),null,2));


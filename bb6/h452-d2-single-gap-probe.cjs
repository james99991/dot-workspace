"use strict";
// Finite prepared-tape probe. Neither the starts nor the counted successors
// certify what happens on the authentic blank run.
const {step}=require("./h452-frontier-big.cjs"),
 {skip}=require("./h452-fast-counted.cjs");
const W=v=>["W",v], O=v=>["O",v], Z=v=>["Z",v];
const literal=(s)=>({q:s.q,l:s.l,r:s.r});
const json=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const donor=s=>s.q===4&&s.l[0]?.[0]==="O"&&s.l[0][1]===3n&&s.l[1]?.[0]==="W"&&
 s.l[1][1]>=3n&&s.l[1][1]%2n===1n&&s.l.at(-1)?.[0]==="O"&&s.l.at(-1)[1]===2n&&
 s.l.at(-2)?.[0]==="W"&&s.l.at(-2)[1]===2n&&s.l.slice(2,-1).every(([x,v],j)=>j%2?
 x==="W"&&v%2n===0n : x==="Z"&&v===2n)&&s.r.length===5&&
 s.r[0][0]==="W"&&s.r[0][1]===2n&&s.r[1][0]==="O"&&s.r[1][1]===2n&&
 s.r[2][0]==="W"&&s.r[3][0]==="O"&&s.r[3][1]===2n&&s.r[4][0]==="W"&&s.r[4][1]===10n;
let rng=0x65787943;
function rand(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n;}


let counts={returns:0,geometrySwitched:0,cap:0,stop:0,enteredOffGeometry:0,rejoined:0,offGeometryAtEnd:0,offGeometryStep:[],simpleGuardFailures:{}}, limit=150000;
for(let h=4;h<=10;h++) for(let trial=0;trial<100;trial++){
 let N=4n**BigInt(h+1),ds=Array.from({length:h},(_,j)=>N/4n**BigInt(j+1));
 const charge=ds[0]+(1039n*N/8n-775823n)/3n;
 let low=19n+BigInt(trial%7);
 let ws=ds.map((d,j)=>j===h-1?2n:j===0?
  ((trial%2===0?charge:2303n*N/8n+4824759n)|1n)+2n*BigInt(rand(10)):
  2n+(low+BigInt(rand(trial%3===0?5:34)))*d/4n);
 const bad=1+rand(h-2);
 const under=2n+2n*BigInt(rand(Number(ds[bad]/2n)));
 ws[bad]=trial%2===0?2n:under;
 let seed={q:4,l:[O(3n),W(ws[0]),...ws.slice(1).flatMap(w=>[Z(2n),W(w)]),O(2n)],r:[W(2n),O(2n),W(N),O(2n),W(10n)]};
 let s=seed,t=0n,k;
 let geometry=true;
 for(let rn=0;rn<6;rn++){
 let returned=false;
 for(k=0;k<limit; k++){
  const g=skip(s),y=g??step(s);
  if(!y){counts.stop++;console.log(json({h,trial,rn,event:"stop",s:literal(s),t,seed,counts,low,bad}));process.exit();}
  s=y;t+=g?g.ms:1n;
  if(donor(s)){
    counts.returns++;
    const nextGeometry=s.r[2][1]===4n**BigInt((s.l.length+1)/2);
    if(!nextGeometry){
     counts.geometrySwitched++;
     counts.offGeometryStep[rn]=(counts.offGeometryStep[rn]??0)+1;
     if(geometry)counts.enteredOffGeometry++;
    }
    if(nextGeometry&&!geometry)counts.rejoined++;
    if(nextGeometry){
     const w=s.l.filter(([t])=>t==="W").map(([,v])=>v);
     const N=s.r[2][1];
     const failures=w.slice(0,-1).reduce((a,v,j)=>
       a+Number(v<N/4n**BigInt(j+1)+(j?2n:1n)),0);
     counts.simpleGuardFailures[failures]=(counts.simpleGuardFailures[failures]??0)+1;
    }
    geometry=nextGeometry;
    returned=true;break;
  }
 }
 if(!returned){counts.cap++;break;}
 }
 if(!geometry)counts.offGeometryAtEnd++;
 if(trial===99)console.log(json({h,counts}));
}

"use strict";
// Regression for the exact-width guard classification in the symbolic replay.
const A=require("node:assert/strict"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const {literalExactSites}=require("./guarded-offset-replay.cjs");
const W=n=>["W",BigInt(n)], O=n=>["O",BigInt(n)], Z=n=>["Z",BigInt(n)];
const words=[O,W,Z].flatMap(f=>[1,2,3,4].map(f));
const ps=[[]];let layer=[[]];
for(let z=0;z<3;z++){
  layer=layer.flatMap(a=>words.filter(w=>a.at(-1)?.[0]!==w[0]).map(w=>[...a,w]));ps.push(...layer);
}
const quiet=[[],[O(1)],[O(2),W(3)],[W(1)],[Z(1),W(3)],[O(4),Z(2),O(1)]];
let moves=0,bail=0,halts=0;
function gaps(base,test){
  A.equal(base.q,test.q);
  let seen=0n;
  for(const z of ["l","r"]){
    A.equal(base[z].length,test[z].length);
    for(let i=0;i<base[z].length;i++){
      const [k,x]=base[z][i],[l,y]=test[z][i],d=y-x;
      A.equal(k,l);
      if(!d)continue;
      A.equal(k,"W");A(d>0n&&d%2n===0n);
      const b=d/2n;
      A.equal(b&seen,0n);seen|=b;
    }
  }
  return seen;
}
function locateGap(base,test){
  return ["l","r"].flatMap(z=>base[z].flatMap((a,i)=>a[1]===test[z][i][1]?[]:[[z,i]]));
}
for(const q of [0,1,2,4,5])for(const x of ps)for(const y of quiet){
  const s=q===0||q===1?{q,l:y,r:x}:{q,l:x,r:y};
  const base=step(s);
  for(const z of ["l","r"])for(let i=0;i<s[z].length;i++){
    if(s[z][i][0]!=="W")continue;
    if(literalExactSites(s).some(([p,k])=>p===z&&k===i)){bail++;continue;}
    const bump=d=>({...s,[z]:s[z].map((w,k)=>k===i?W(w[1]+d):w)});
    const t=step(bump(2n)),u=step(bump(26n));
    if(!base){A.equal(t,null);A.equal(u,null);halts++;continue;}
    A(t&&u);
    A.equal(gaps(base,t),1n);A.equal(gaps(base,u),13n);
    A.deepEqual(locateGap(base,t),locateGap(base,u));
    moves++;
  }
}
const bins={};
for(let n=1;n<=6;n++)for(let v=0;v<=20;v++){
  const b=3000+120*v; const expanded=Array.from({length:n},(_,i)=>W(b*4**i)).flatMap((w,i)=>i?[O(2),w]:[w]);
  const frames=[
    ["tall",{q:1,l:[O(3),W(5),Z(2),W(12)],r:[O(1),Z(1),O(1),...expanded]}],
    ["short",{q:1,l:[O(3),W(1),Z(1),W(16),Z(2),W(12)],r:[O(1),Z(1),O(1),...expanded]}],
    ["ffour",{q:5,l:[O(1),W(4),Z(1),W(19+2*v),Z(2),W(12)],r:[Z(1),O(1),...expanded]}],
    [n>=3?"along":"apacket",{q:0,l:[O(1),Z(1),W(2),O(2),W(1),Z(1),W(20+2*v),Z(2),W(12)],r:expanded}],
    ["aodd",{q:0,l:[O(1),W(3),O(2),W(1),Z(1),W(21+2*v),Z(2),W(12)],r:[O(2),W(b)]}]];
  for(const [kind,s] of frames){
    const h=skip(s);if(!h)continue;
    const exact={ffour:[1],apacket:[2,4],along:[2,4],aodd:[1,3],short:[1],tall:[]}[kind];
    let last=0n,mask=0n;
    const t={q:s.q,...Object.fromEntries(["l","r"].map(z=>[z,s[z].map(([k,a],i)=>{
      if(k!=="W"||z==="l"&&exact.includes(i))return [k,a];
      const bit=1n<<last++;mask|=bit;return W(a+2n*bit);
    })]))};
    const g=skip(t,h.ms);A(g);A.equal(g.ms,h.ms);
    A.equal(gaps(h,g),mask);
    bins[kind]=(bins[kind]??0)+1;
  }
}
console.log(JSON.stringify({moves,bail,halts,bins}));

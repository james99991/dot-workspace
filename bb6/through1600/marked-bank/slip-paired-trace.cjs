"use strict";
const A=require("node:assert/strict"), fs=require("node:fs"), path=require("node:path");
const repo=path.resolve(process.argv[2]);
const {step}=require(path.join(repo,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(repo,"h452-fast-counted.cjs"));
const ds=fs.readFileSync(process.argv[3],"utf8").trim().split("\n").map(JSON.parse);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const strs=Object.entries(low).map(([d,w])=>[Number(d),BigInt(w)]);
const adapt=s=>({q:s.q,l:s.l.map(([k,v])=>[k,BigInt(v)]),r:s.r.map(([k,v])=>[k,BigInt(v)])});
let p=adapt(ds[1].s),q=adapt(ds[1].s);
const want=adapt(ds[2].s),target=BigInt(ds[2].i);
const idx=q.l.flatMap(([k],i)=>k==="W"?[i]:[]);
const changed=strs.map(([d,w])=>{const i=idx.at(-1-d);const x=q.l[i][1];q.l[i][1]=w;return [d,x-w]});
let t=BigInt(ds[1].i),ks={},headRead={},otherHead={},first=null,near=[],i=0;
function cmp(a,b,active) {
 const L=Math.min(a.length,b.length,2);
 for(let j=0;j<L;j++){
  const [k,v]=a[j],[k1,w]=b[j];
  if(k===k1&&v!==w){
    const c=j+":"+k;
    active[c]=(active[c]??0)+1;
    if(near.length<16)near.push({call:i,mode:p.q,side:active===headRead?"read":"other",idx:j,tag:k,minBits:(v<w?v:w).toString(2).length});
  }
 }
}
function kind(g){return !g?"literal":g.ffour?"ffour":g.along?"along":g.aodd?"aodd":g.apacket?"apacket":"core";}
while(t<target&&i<1000000){
 const a=skip(p),b=skip(q),p1=a??step(p),q1=b??step(q);
 const da=a?.ms??1n,db=b?.ms??1n;
 if(!p1||!q1||da!==db||p1.q!==q1.q||p1.l.length!==q1.l.length||p1.r.length!==q1.r.length||kind(a)!==kind(b)){
  first={call:i,kind:[kind(a),kind(b)],mode:[p.q,q.q],deltaEqual:da===db};break;
 }
 const code=kind(a);
 ks[code]=(ks[code]??0)+1;
 if(!a){const readRight=p.q===0||p.q===1;cmp(readRight?p.r:p.l,readRight?q.r:q.l,headRead);cmp(readRight?p.l:p.r,readRight?q.l:q.r,otherHead);}
 t+=da;i++;
 p={q:p1.q,l:p1.l,r:p1.r};q={q:q1.q,l:q1.l,r:q1.r};
}
const ww=s=>s.l.flatMap(([k,v])=>k==="W"?[v]:[]);
const ps=ww(p),qs=ww(q),wr=ww(want);
const diff=ps.flatMap((v,k)=>v!==qs[k]?[{depth:ps.length-1-k,delta:v-qs[k]}]:[]);
const heads=diff.find(x=>x.depth===1147)?.delta;
const old=changed.find(x=>x[0]===1148)[1];
const slope=heads!==undefined&&old!==0n&&heads%old===0n?String(heads/old):null;
console.log(JSON.stringify({calls:i,reached:t===target,baselineExact:ps.length===wr.length&&ps.every((z,j)=>z===wr[j]),first,ks,headRead,otherHead,near,
affected:diff.map(x=>x.depth),exposedSlopeOne:diff.filter(x=>x.depth!==1147).every(x=>x.delta===changed.find(z=>z[0]===x.depth)?.[1]),shiftedHeadSlope:slope}));

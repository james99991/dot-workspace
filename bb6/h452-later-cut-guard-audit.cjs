// Usage: node bb6/h452-later-cut-guard-audit.cjs "$PWD/bb6" INDICES ledger.jsonl [extra ledgers]
// A counted-model audit, not a proof of the pre-cut operational schedule.
"use strict";
const fs=require("fs"), A=require("assert/strict"), root=process.argv[2];
const {step}=require(root+"/h452-frontier-big.cjs"),{skipCountOnly:skip}=require(root+"/h452-fast-counted.cjs");
const rows=new Map();
for(const f of process.argv.slice(4)) for(const l of fs.readFileSync(f,"utf8").trim().split("\n")){const p=JSON.parse(l);rows.set(p.index,p);}
const ser=x=>JSON.stringify(x,(_,v)=>typeof v==="bigint"?String(v):v);
const conf=({q,l,r})=>({q,l,r});
const four=i=>4n**BigInt(i);
const mode=a=>!a?"literal":a.ffour?"ff":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
const donor=(ws,N)=>({q:4,l:[["O",3n],...ws.flatMap((w,i)=>i===ws.length-1?[["W",w]]:[["W",w],["Z",2n]]),["O",2n]],r:[["W",2n],["O",2n],["W",N],["O",2n],["W",10n]]});
function diff(a,b,off){
 if(a.q!==b.q||a.l.length!==b.l.length||a.r.length!==b.r.length)return null;
 let found=null;
 for(const p of ["l","r"])for(let i=0;i<a[p].length;i++){
  const [k,v]=a[p][i],[t,w]=b[p][i];
  if(k!==t)return null;
  if(v!==w){if(found||w-v!==off)return null;found=[p,i];}
 }
 return found;
}
function required(s,jump,p,i){
 if(!jump)return 4n; // sufficient for a marked W through every literal macro row
 if(jump.ffour){
   const times=jump.ms/(27n*four(jump.mw));
   if(p==="l")return i===3?2n*times+1n:2n;
   return i===s.r.length-1?2n:6n*four((i-2)/2)*times+2n;
 }
 if(jump.apacket){
   const two=s.r.length===3,times=jump.ms/(two?432n:108n);
   if(p==="l")return i===6?2n*times+2n:2n;
   return two&&i===0?6n*times+2n:2n;
 }
 if(jump.aodd)return p==="l"&&i===5?2n*(jump.ms/108n)+1n:2n;
 if(jump.along){
   const times=jump.ms/(27n*four(jump.mw));
   if(p==="l")return i===6?2n*times+2n:2n;
   return i===s.r.length-1?2n:6n*four(i/2)*times+(i===0?4n:2n);
 }
 if(p==="l")return i===1?3n:2n;
 return i===s.r.length-1?2n:(s.l[1][1]>=3n?4n:2n)*four((i-3)/2)+2n;
}
// A sufficient lower bound for each planned segment, pulled back to the
// INITIAL marked width. This does not claim a symbolic description of the
// entire sequence of segments; that is the next proof obligation.
for(const idx of process.argv[3].split(",").map(Number)){
 const p=rows.get(idx);A(p,idx);const xs=p.before.map(BigInt),h=xs.length,N=BigInt(p.beforeScale),ix=348;
 const D=N/four(ix+1), w=xs[ix], W=19n*D/4n+2n,off=W-w;
 let a=donor(xs,N),b=donor(xs.map((x,j)=>j===ix?W:x),N),pos=["l",2*ix+1],t=0n,k=0;
 const episodes=[]; const best=new Map(), variations=new Map(), bigRises=[], buckets=new Map();let minRawDebit=0n,maxRawDebit=0n,maxLiteralDebt=0n,minLiteralDebt=0n,literalDebt=0n;
 for(;k<2000000;k++){
  const x=skip(a), y=skip(b);
  const [p,i]=pos,orig=a[p][i][1];
  if((x?.ms??1n)!==(y?.ms??1n)||mode(x)!==mode(y)){
    A(!x&&y&&mode(y)==="B");
    const R=required(b,y,p,i)-(orig-w);
    const peak=[...best.values()].sort((a,b)=>a.req>b.req?-1:a.req<b.req?1:0)[0];
    const v=n=>[n/D,n%D];
    console.log(ser({idx,k,h,peak:{...peak,widthFloor:v(peak.req),gap:v(w-peak.req)},cut:{p,i,required:v(R),debit:v(w-orig)},episodes,variations:[...variations],bigRises,buckets:[...buckets],rawDebit:[v(minRawDebit),v(maxRawDebit)],literalDebt:[minLiteralDebt,maxLiteralDebt,literalDebt],families:[...best].map(([key,obj])=>[key,{...obj,req:v(obj.req),slack:v(w-obj.req)}])}));
    const e=D/16n;
    A.equal(peak.req,45n*e+4n);
    A.equal(R,46n*e+2n);
    A.equal(w-orig,45n*e);
    A.equal(best.get("B").req,45n*e+2n);
    A.equal(episodes.length,79);
    A.deepEqual([...best.keys()],["literal","B"]);
    A.equal(literalDebt,52n);
    A.equal(variations.get("B+"),12);
    A(w>=peak.req&&w<R);break;
  }
  let min=required(a,x,p,i);
  if(min%2n!==orig%2n)min++;
  A(min<=orig,ser({idx,k,p,i,mode:mode(x),min,orig}));
  const req=min-(orig-w),md=mode(x);
  if(!best.has(md)||best.get(md).req<req)best.set(md,{k,relativeTime:[t/N,t%N],relativePosition:p==="r"?[p,i,a.r.length]:[p,i,a.l.length],req});
  const real=x??step(a),virtual=y??step(b);
  A(real&&virtual);
  // Independently check the claimed minimum for active, near-head rails;
  // for literal rows all W-sensitive tests are on the top two tokens.
  if((!x&&i<2)||(x&&i<8)){
    const low={...a,[p]:a[p].map((e,z)=>z===i?[e[0],min]:e)};
    const test= x?skip(low,x.ms):step(low);
    A(test&&(!x||test.ms===x.ms),ser({idx,k,low:slice(low),min,md}));
    if(min!==orig)A(diff(test,real,orig-min),ser({idx,k,p,i,md,min,orig}));
  }
  const npos=diff(real,virtual,off);A(npos,ser({idx,k}));
  const q=orig-real[npos[0]][npos[1]][1];
  if(p!==npos[0]){
    const e=D/16n, debit=w-orig;
    episodes.push({k,p,i,to:npos,t:[t/N,t%N],debit:[debit/e,debit%e],delta:q,
      minNear:a.l.slice(0,4).map(([z,c])=>[z,c%32n]),rightNear:a.r.slice(0,5).map(([z,c])=>[z,c%32n])});
  }
  if(q!==0n){
    const key=md+(q>0n?"−":"+");
    variations.set(key,(variations.get(key)??0)+1);
    if(!x){literalDebt+=q; if(literalDebt>maxLiteralDebt)maxLiteralDebt=literalDebt;if(literalDebt<minLiteralDebt)minLiteralDebt=literalDebt;}
    if(x&&q<0n&&bigRises.length<12)bigRises.push({k,p,i,q});
    if(x&&q>0n){const key=`${md}/${sType(a)}`; buckets.set(key,(buckets.get(key)??0)+1);}
  }
  const spent=w-real[npos[0]][npos[1]][1];
  if(spent>maxRawDebit)maxRawDebit=spent;if(spent<minRawDebit)minRawDebit=spent;
  t+=x?.ms??1n;a=real;b=virtual;pos=npos;
 }
 A(k===533*h+3457,ser({idx,k,h}));
}
function sType(s){return s.l[1]?.[1]>=3n?"tall":"short";}
function slice(s){return [s.q,s.l.slice(0,7),s.r.slice(0,7)];}

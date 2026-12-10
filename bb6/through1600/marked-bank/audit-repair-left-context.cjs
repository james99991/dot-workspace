"use strict";
// Prepared diagnostic only. Compare every counted call with the same
// tape restricted to a shallow left prefix; the right tape is unchanged.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const input=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const low=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const count=Number(process.argv[5]||5341);
const len=Number(process.argv[6]||331);
const tagged = process.argv[7]==="tagged";
A(Number.isSafeInteger(count)&&count>=1);
A(Number.isSafeInteger(len)&&len>=1);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const s={q:input.s.q,l:input.s.l.map(([t,v])=>[t,BigInt(v)]),r:input.s.r.map(([t,v])=>[t,BigInt(v)])};
const W=s.l.flatMap(([t],i)=>t==="W"?[i]:[]);
for(const [k,[d,lo]] of Object.entries(low).entries())
  s.l[W.at(-1-Number(d))][1]=BigInt(lo)+(tagged ? (2n<<BigInt(k)) : 0n);
const sameStack=(a,b)=>a.length===b.length&&a.every(([t,w],i)=>b[i][0]===t&&b[i][1]===w);
const suffix=s.l.slice(len);
let a=s,b={...s,l:s.l.slice(0,len)};
let minLength=b.l.length,firstMin=0,t=0n;
for(let i=0;i<count;i++){
  const ak=skip(a), bk=skip(b);
  A.equal(!!ak,!!bk,"branch "+i);
  if(ak) A.equal(ak.ms,bk.ms,"time "+i);
  a=ak??step(a); b=bk??step(b);
  A(a&&b,"non-total call "+i);
  A.equal(a.q,b.q,"mode "+i);
  A(sameStack(a.r,b.r),"right "+i);
  A(sameStack(a.l,[...b.l,...suffix]),"left "+i);
  if(b.l.length<minLength){minLength=b.l.length;firstMin=i+1;}
  t+=ak?ak.ms:1n;
}
console.log(JSON.stringify({calls:count,tagged,prefixTokens:len,untouchedLeftTokens:suffix.length,minLength,firstMin,macro:String(t),kernelVerified:false}));

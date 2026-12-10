"use strict";
// Reproduce matching quotient vectors and distinguish literal access to
// the differing widths from mere matching of accelerated schedules.
// Arguments: model directory, donor json at -2, +2, +4, call cap.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const D=process.argv.slice(3,6).map(f=>JSON.parse(fs.readFileSync(f,"utf8")));
const cap=Number(process.argv[6]??90000);
function init(d,k){
 let L=d.L.map(BigInt), Q=(2n**BigInt(d.scaleBits))/1024n;
 for(let j=0;j<k;j++){
  const charge=256n*Q+(132992n*Q-775823n)/3n;
  A(L[0]>=charge);
  const old=L.slice(1,-1).reverse().map((w,i)=>{
   const debit=14n*4n**BigInt(i+1);A(w>=debit+2n);return w-debit;
  }).reverse();
  L=[1179136n*Q+4824759n,L[0]+2n-charge,...old,2n]; Q*=4n;
 }
 A(L.at(-1)===2n&&(L[0]%2n===1n));
 return {Q,L,q:4,l:[["O",3n],["W",L[0]],...L.slice(1).flatMap(w=>[["Z",2n],["W",w]]),["O",2n]],r:[["W",2n],["O",2n],["W",1024n*Q],["O",2n],["W",10n]]};
}
function pair(name,s,t){
 const p=s.L.slice(1,-1).reverse(), pp=t.L.slice(1,-1).reverse();
 A.equal(s.Q,t.Q); A.equal(p.length,pp.length);
 const diffs=[],failed=[];
 for(let i=0,unit=4n;i<p.length;i++,unit*=4n){
  const q=(p[i]-2n)/unit, qq=(pp[i]-2n)/unit;
  A.equal(q,qq);
  if(p[i]!==pp[i])diffs.push(i+1);
  if(q<14n)failed.push({depth:i+1,quotient:Number(q),sameExactWidth:p[i]===pp[i]});
 }
 const result={name,scale:s.r[2][1].toString(2).length-1,sameHead:s.L[0]===t.L[0],differentWidths:diffs.length,diffDepths:[diffs[0],diffs.at(-1)],failed,cap};
 const kind=a=>!a?"literal":a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
 const head=(a,k=6)=>a.slice(0,k).map(([v,w])=>[v,w<1000000000n?String(w):"bits:"+w.toString(2).length]);
 let firstValueRead=null,firstRead=null,firstGuardedDiff=null,firstUnlikeTag=null,firstChangeCount=null,n=diffs.length+Number(!result.sameHead);
 let firstDifferentBQuotient=null, paidChangedWidths=0, identicalBQuotients=0, minInteriorBSlack=null;
 let last=null,end=0,maxReach={l:0,r:0},maxGuardHits=0, firstWindowUse=null;
 for(let j=0;j<cap;j++){
  A.equal(s.q,t.q); A.equal(s.l.length,t.l.length); A.equal(s.r.length,t.r.length);
  const a=skip(s),b=skip(t), f=kind(a),g=kind(b);
  A.equal(f,g,"skip kind @ "+j);
  A.equal(a?.ms??1n,b?.ms??1n,"macro duration @ "+j);
  const edge=s.q===0||s.q===1?'r':'l';
  // Literal step reads at most two explicit input tokens. It may also
  // merge its write with the front of the other half. Keep those distinct.
  let count=0,union={l:[],r:[]};
  for(const side of ['l','r']){
   for(let i=0;i<s[side].length;i++){
    const [tag,u]=s[side][i],[tt,v]=t[side][i];
    if(tag!==tt&&!firstUnlikeTag)firstUnlikeTag={j,side,i,tag,tt};
    if(tag===tt&&u===v)continue;
    count++; union[side].push(i);
   }
   if(union[side].length)maxReach[side]=Math.max(maxReach[side],s[side].length-union[side][0]);
  }
  if(count!==n&&!firstChangeCount)firstChangeCount={j,from:n,to:count};
  const x=s[edge], q=s.q;
  const usesSecond=x[0]?.[0]==="O" && (q===1 || (q===2 && x[0][1]===3n) ||
    (q===4 && x[0][1]===1n) || (q===5 && x[0][1]%2n===1n));
  if(f==="literal"&&!firstValueRead&&union[edge].some(x=>x===0||(x===1&&usesSecond)))
    firstValueRead={j,edge,token:union[edge][0],mode:q,baseline:{l:head(s.l),r:head(s.r)}};
  if(f==="literal"&&!firstRead&&union[edge].some(x=>x<2))
   firstRead={j,edge,token:union[edge][0],mode:s.q,baseline:{l:head(s.l),r:head(s.r)},paired:{l:head(t.l),r:head(t.r)}};
  if(f==="literal"&&!firstWindowUse&&union[edge==='l'?'r':'l'].some(x=>x===0))
   firstWindowUse={j,writeSide:edge==='l'?'r':'l',mode:s.q};
  if(f==="B"&&union.r.some(x=>x>=3)){
   if(!firstGuardedDiff)firstGuardedDiff={j,kind:f,side:"r",firstChanged:union.r.find(x=>x>=3),widthCount:union.r.length};
   if(j===firstGuardedDiff?.j) Object.assign(firstGuardedDiff,{baseline:{l:head(s.l),r:head(s.r)},paired:{l:head(t.l),r:head(t.r)}});
   maxGuardHits=Math.max(maxGuardHits,union.r.length);
   for(const i of union.r){
    if(i<3||i%2===0||i===s.r.length-1) continue;
    const depth=(i-3)/2, shift=2n*BigInt(depth);
    const v=(s.r[i][1]-2n)>>shift, z=(t.r[i][1]-2n)>>shift;
    const sv=s.l[1][1]>=3n?4n:2n, sz=t.l[1][1]>=3n?4n:2n;
    A.equal(sv,sz); A(v>=sv&&z>=sz);
    paidChangedWidths++;
    if(v===z) identicalBQuotients++;
    else if(!firstDifferentBQuotient)firstDifferentBQuotient={j,depth,
      qBits:[v,z].map(w=>w.toString(2).length),guard:Number(sv)};
    const slack=(v<z?v:z)-sv;
    if(minInteriorBSlack===null||slack<minInteriorBSlack)minInteriorBSlack=slack;
   }
  } else if((f==="ffour"||f==="al"||f==="ap"||f==="ao")&&union.r.length&&!firstGuardedDiff)
    firstGuardedDiff={j,kind:f,side:"r",firstChanged:union.r[0],widthCount:union.r.length};
  const u=a??step(s),v=b??step(t); A(u&&v,"stopped @ "+j);
  s=u;t=v;end=j+1;last=union;
 }
 return {...result,matchedCalls:end,firstDifferentBQuotient,paidChangedWidths,identicalBQuotients,minInteriorBSlack:String(minInteriorBSlack),firstValueRead,firstRead,firstWindowUse,firstGuardedDiff,firstUnlikeTag,firstChangeCount,maxReach,maxGuardHits,
   finalDifferences:last&&{l:last.l.length,r:last.r.length},kernelVerified:false};
}
for(const [name,s,t] of [
 ["small",init(D[0].other,109),init(D[1].other,109)],
 ["large",init(D[0].base,0),init(D[2].other,0)]
]) console.log(JSON.stringify(pair(name,s,t)));

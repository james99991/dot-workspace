"use strict";
// Prepared probe: add two to the rail that blocked the two B budgets.
// This is an independent sensitivity test, not the authentic blank proof.
const A=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const row=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
let s={q:row.s.q,l:row.s.l.map(([k,w])=>[k,BigInt(w)]),r:row.s.r.map(([k,w])=>[k,BigInt(w)])};
const L=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng)) s.l[L.at(-1-Number(d))][1]=BigInt(w);
for(let j=0;j<42796;j++)s=skip(s)??step(s);
let t={q:s.q,l:s.l.map(x=>[...x]),r:s.r.map(x=>[...x])};
const side=process.argv[5]||"r", ix=Number(process.argv[6]||1145);
const i=t[side].flatMap(([k],i)=>k==="W"?[i]:[])[ix];
const delta=BigInt(process.env.H452_PAYER_DELTA||"2");
A(delta!==0n&&delta%2n===0n);
const entryWidth=s[side][i][1];
t[side][i][1]+=delta;
A(t[side][i][1]>0n);
const unit=4n**BigInt(ix);
const entryReserve=[s,t].map(f=>String((f[side][i][1]-2n)/unit));
const entryParity=[s,t].map(f=>String(f[side][i][1]%2n));
const stages=[],kinds={};
const mode=x=>!x?"literal":x.ffour?"ffour":x.apacket?"ap":x.aodd?"ao":x.along?"al":"B";
let initialSide=side,previousSide=side,firstFailure=null,minToken=Infinity,blockedApproaches=[];
let maxCoreFloor=null,coreFloors=0;
function locate(j){
 let marks=[];
 for(const a of ["l","r"]){
  let wid=-1; A.equal(s[a].length,t[a].length);
  for(let jj=0;jj<s[a].length;jj++){
    const [k,v]=s[a][jj],[kk,vv]=t[a][jj];A.equal(k,kk);
    if(k==="W")wid++;
    if(v===vv)continue;
    A(k==="W"&&vv-v===delta,"change at "+j);
    marks.push({side:a,wid,token:jj,bits:v.toString(2).length,width:v<1024n?String(v):null,perturbed:vv<1024n?String(vv):null});
  }
 }
 A.equal(marks.length,1,"lineage at "+j);
 return marks[0];
}
for(let j=42796;j<=215510;j++){
 const edge=s.q===0||s.q===1?"r":"l";
 if(j%25===0||j===42796||j===215510){
   const f=locate(j);
   if(f.side!==previousSide||j===42796||j===215510){
      stages.push({call:j,...f});previousSide=f.side;
   }
   minToken=Math.min(minToken,f.token);
   if(f.token<=4&&edge===f.side&&blockedApproaches.length<30)blockedApproaches.push({call:j,...f,mode:s.q});
 }
 if(j===215510)break;
 const a=skip(s),b=skip(t),u=a??step(s),v=b??step(t);
 if(!u||!v||u.q!==v.q||u.l.length!==v.l.length||u.r.length!==v.r.length||mode(a)!==mode(b)||(a?.ms??1n)!==(b?.ms??1n)){
  const atGate=locate(j);
  const oldValue=s[atGate.side][atGate.token][1];
  firstFailure={call:j,paidDebitMatchesEntryMinusTwo:entryWidth-oldValue===entryWidth-2n,windowBelow4:(oldValue+delta<4n),mode:[s.q,t.q],kinds:[mode(a),mode(b)],clockEqual:(a?.ms??1n)===(b?.ms??1n),probe:locate(j)};
  break;
 }
 if(process.env.H452_AUDIT_FLOORS==="1"&&mode(a)==="B"){
   const mark=locate(j);
   if(mark.side==="r"){
     A(mark.token===3+2*mark.wid);
     const w=s.r[mark.token][1];
     const charge=(s.l[1][1]>=3n?4n:2n)*4n**BigInt(mark.wid);
     const min=mark.token===s.r.length-1?2n:charge+2n;
     const minOffset=min-w;
     A(minOffset<=0n);
     if(!maxCoreFloor||minOffset>maxCoreFloor.offset)
       maxCoreFloor={call:j,rail:mark.wid,offset:minOffset,headWidth:w<1024n?String(w):null,requiredWidth:min<1024n?String(min):null};
     coreFloors++;
   }
 }
 kinds[mode(a)]=(kinds[mode(a)]??0)+1;
 s=u;t=v;
}
function findDonor(s){
 let ms=0n;
 for(let j=0;j<600000;j++){
  const {q,l,r}=s;
  if(q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&r[1][0]==="O"&&r[1][1]===2n&&
    r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&r[4][0]==="W"&&r[4][1]===10n&&r[2][1]>0n&&(r[2][1]&(r[2][1]-1n))===0n&&
    l.length>=5&&l.length%2===1&&l[0]?.[0]==="O"&&l[0][1]===3n&&l[1]?.[0]==="W"&&l[1][1]>=3n&&
    l.at(-1)?.[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)?.[1]===2n&&
    l.slice(2,-1).every(([tag,v],i)=>i%2===0?tag==="Z"&&v===2n:tag==="W"&&v>=2n&&v%2n===0n)){
    return {calls:j,scaleBits:r[2][1].toString(2).length-1,clockDigits:String(ms).length,L:l.filter(([k])=>k==="W").map(([,w])=>w)};
  }
  const a=skip(s),y=a??step(s);if(!y)return {haltProposal:j};
  ms+=a?.ms??1n;s=y;
 }
 return {cap:600000};
}
let donorComparison=null;
if(process.env.H452_COMPARE_DONORS==="1"&&firstFailure){
 const base=findDonor(s),other=findDonor(t);
 const matched=base.L&&other.L?base.L.filter((w,i)=>w===other.L[i]).length:null;
 if(process.env.H452_DONOR_OUTPUT)fs.writeFileSync(process.env.H452_DONOR_OUTPUT,JSON.stringify({delta:String(delta),base,other},(_,v)=>typeof v==="bigint"?String(v):v));
 const clean=({L,...x})=>({...x,leftWidths:L?.length});
 donorComparison={base:clean(base),perturb:clean(other),sameWidthsAtHeadIndexedPosition:matched};
}
console.log(JSON.stringify({delta:String(delta),initialSide,ix,entryReserve,entryParity,stages,minToken,firstFailure,kinds,blockedApproaches,donorComparison,coreFloors,maxCoreFloor:maxCoreFloor&&{...maxCoreFloor,offset:String(maxCoreFloor.offset)},kernelVerified:false}));

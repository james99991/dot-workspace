"use strict";
// Apply a Skelet #26 style reset-budget diagnostic to H452.
// This replays a prepared fixture only; it is not a blank-tape proof.
const A=require("node:assert/strict"),path=require("node:path"),fs=require("node:fs");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const raw=JSON.parse(fs.readFileSync(process.argv[3],"utf8").trim().split("\n")[1]);
const rng=JSON.parse(fs.readFileSync(process.argv[4],"utf8"));
const S=raw.s;
let s={q:S.q,l:S.l.map(([k,w])=>[k,BigInt(w)]),r:S.r.map(([k,w])=>[k,BigInt(w)])};
const names=s.l.flatMap(([k],i)=>k==="W"?[i]:[]);
for(const [d,w] of Object.entries(rng))s.l[names.at(-1-Number(d))][1]=BigInt(w);
let j=0;
function advance(){s=skip(s)??step(s);A(s,"prepared model stopped at "+j);j++;}
const isDonor=({q,l,r})=>q===4&&r.length===5&&r[0][0]==="W"&&r[0][1]===2n&&
 r[1][0]==="O"&&r[1][1]===2n&&r[2][0]==="W"&&r[3][0]==="O"&&r[3][1]===2n&&
 r[4][0]==="W"&&(r[4][1]===10n||process.env.H452_WIDE_DONOR==="1"&&r[4][1]>=2n&&r[4][1]%2n===0n)&&l.length>=5&&l.length%2===1&&l[0][0]==="O"&&l[0][1]===3n&&l[1][0]==="W"&&l[1][1]>=3n&&
 l.at(-1)[0]==="O"&&l.at(-1)[1]===2n&&l.at(-2)[1]===2n&&
 l.slice(2,-1).every(([k,v],i)=>i%2===0?k==="Z"&&v===2n:k==="W"&&v%2n===0n&&v>=2n);
function measure(){
 A(isDonor(s));
 const N=s.r[2][1], W=s.l.filter(([k])=>k==="W").map(([,w])=>w), n=W.length;
 A.equal(N,4n**BigInt(n+1));
 const q=[],underpaid=[];
 let p=4n;
 for(let d=1;d<n-1;d++,p*=4n){
  const w=W.at(-1-d);
  q[d]=(w-2n)/p;
  if(w<14n*p+2n)underpaid.push(d);
 }
 const min=q.slice(1).reduce((a,b)=>a<b?a:b);
 // This head reserve cannot pay a different tape width's debt.
 const head=W[0],headNeed=N/4n+(1039n*N/8n-775823n)/3n;
 return {j,N,W,n,min,head,headNeed,underpaid,tape:s,
  datum:{dispatch:j,scale:N.toString(2).length-1,rails:n,
         headUnits:String(head/(N/16n)),requiredHeadUnits:String(headNeed/(N/16n)),
         minDeepReserve:String(min),ordinaryDeepRequired:14,underpaidDepths:underpaid,terminalWidth:String(s.r[4][1])}};
}
while(j<215510)advance();
const before=measure();
const results=[before.datum];
console.log(JSON.stringify({checkpoint:before.datum}));
let prev=before;
const count=Number(process.argv[5]??2);
for(let z=1;z<count;z++){
 do{
  advance();
  if(j-prev.j>=1500000){
   console.log(JSON.stringify({preparedOnly:true,results,openAfterDispatch:j}));
   process.exit(0);
  }
 }while(!isDonor(s));
 const next=measure();
 if(prev.N===next.N&&prev.n===next.n){
  const sameGrade=[];
  for(let d=1,p=4n;d<prev.n-1;d++,p*=4n)if(prev.W.at(-1-d)-next.W.at(-1-d)===4n*p)sameGrade.push(d);
  next.datum.debitFourDepthCount=sameGrade.length;
  next.datum.debitFourFirst=sameGrade[0];
  next.datum.debitFourLast=sameGrade.at(-1);
  next.datum.headIncreased=next.head>prev.head;
  if(prev.underpaid.length===1&&next.underpaid.length===1&&prev.underpaid[0]===next.underpaid[0]){
   const d=prev.underpaid[0],unit=4n**BigInt(d);
   const debit=prev.W.at(-1-d)-next.W.at(-1-d);
   next.datum.criticalDebitWholeUnits=String(debit/unit);
   next.datum.criticalDebitExactFour=debit===4n*unit;
   next.datum.criticalBorrowsRemainder=(prev.W.at(-1-d)-2n)%unit<debit%unit;
   next.datum.beforeRemainderTop1024=String(1024n*((prev.W.at(-1-d)-2n)%unit)/unit);
   next.datum.afterRemainderTop1024=String(1024n*((next.W.at(-1-d)-2n)%unit)/unit);
   next.datum.sameScaleResetRankBefore=String(prev.min/4n);
   next.datum.sameScaleResetRankAfter=String(next.min/4n);
  }
 }
 results.push(next.datum);
 console.log(JSON.stringify({checkpoint:next.datum}));
 prev=next;
}
if(process.env.H452_COMPARE==="1"&&prev.j!==before.j){
 const limit=Number(process.env.H452_COMPARE_LIMIT??150000);
 let L=before.tape,R=prev.tape;
 const stamp=x=>[x.q,x.l.length,x.r.length,x.l.slice(0,8).map(([k])=>k).join(""),x.r.slice(0,8).map(([k])=>k).join("")];
 const detail=x=>[x.q,x.l.slice(0,8).map(([k,w])=>[k,w>1000000000n?"bits:"+w.toString(2).length:String(w)]),x.r.slice(0,8).map(([k,w])=>[k,w>1000000000n?"bits:"+w.toString(2).length:String(w)])];
 const fund=x=>{
  if(x.q!==1||x.l[0]?.[0]!=="O"||x.l[0][1]!==3n||x.l[1]?.[0]!=="W"||x.l[1][1]<3n||
      x.r[0]?.[0]!=="O"||x.r[0][1]!==1n||x.r[1]?.[0]!=="Z"||x.r[1][1]!==1n||
      x.r[2]?.[0]!=="O"||x.r[2][1]!==1n||x.r.length%2!==0)return null;
  let c=4n; const bad=[];
  for(let i=3;i<x.r.length;i+=2,c*=4n){
   const [k,w]=x.r[i],end=i===x.r.length-1,needed=end?2n:c+2n;
   if(k!=="W"||!end&&(x.r[i+1][0]!=="O"||x.r[i+1][1]!==2n))return null;
   if(w%2n||w<needed)bad.push({depthFromHead:(i-3)/2,depthFromTerminal:(x.r.length-1-i)/2,
      even:w%2n===0n,widthUnits:String((w-2n)/c),shortfallUnitsCeil:w<needed?String((needed-w+c-1n)/c):"0"});
  }
  return bad;
 };
 const tagged=x=>{
  const l=x.l.map(([k,w])=>[k,w]),wi=l.flatMap(([k],i)=>k==="W"?[i]:[]);
  for(let d=1291;d<=1294;d++)l[wi.at(-1-d)][1]+=2n<<BigInt(d-1291);
  return {...x,l};
 };
 let TL=process.env.H452_TRACE==="1"?tagged(L):null;
 let TR=process.env.H452_TRACE==="1"?tagged(R):null;
 let stable=true;
 let found=false;
 for(let j=0;j<limit;j++){
  const U=skip(L),V=skip(R),A1=U??step(L),B1=V??step(R);
  if(!A1||!B1||!!U!==!!V||JSON.stringify(stamp(A1))!==JSON.stringify(stamp(B1))){
   console.log(JSON.stringify({pairedPrefix:j,before:[detail(L),detail(R)],chosenCore:[!!U,!!V],
     after:[A1?stamp(A1):null,B1?stamp(B1):null],tallCoreUnpaid:[fund(L),fund(R)]}));
   if(stable&&TL&&TR){
    const changes=(x,y)=>(x.r.flatMap(([k,v],i)=>{
     const w=y.r[i]?.[1]; return k==="W"&&w!==undefined&&w!==v?[[Math.floor((i-3)/2),String(w-v)]]:[];
    }));
    console.log(JSON.stringify({pairedPrefix:j,rightWidthTagChanges:[changes(L,TL),changes(R,TR)]}));
   }
   found=true;break;
  }
  if(stable&&TL&&TR){
   const u=skip(TL),v=skip(TR),Y=u??step(TL),Z=v??step(TR);
   if(!Y||!Z||u?.ms!==U?.ms||v?.ms!==V?.ms||
      JSON.stringify(stamp(Y))!==JSON.stringify(stamp(A1))||
      JSON.stringify(stamp(Z))!==JSON.stringify(stamp(B1))){
    stable=false; console.log(JSON.stringify({taggedPathDivergedAt:j}));
   }else{TL=Y;TR=Z;}
  }
  L=A1;R=B1;
 }
 if(!found)console.log(JSON.stringify({pairedPrefixAtLeast:limit}));
}
if(process.env.H452_COMMON==="1"&&prev.j!==before.j){
 const limit=Number(process.env.H452_COMMON_LIMIT??250000);
 let L=before.tape,R=prev.tape,aligned=0,logical=0n,firstSkipDifference=null,found=false;
 const sig=x=>[x.q,x.l.length,x.r.length,x.l.slice(0,8).map(([k])=>k).join(""),x.r.slice(0,8).map(([k])=>k).join("")];
 const detail=x=>[x.q,x.l.slice(0,5).map(([k,w])=>[k,w>1000000000n?"bits:"+w.toString(2).length:String(w)]),x.r.slice(0,5).map(([k,w])=>[k,w>1000000000n?"bits:"+w.toString(2).length:String(w)])];
 for(;aligned<limit;aligned++){
  const U=skip(L),V=skip(R),common=!!U&&!!V&&U.ms===V.ms&&JSON.stringify(sig(U))===JSON.stringify(sig(V));
  if(!common&&(U||V)&&firstSkipDifference===null)firstSkipDifference={aligned,macro:String(logical),offered:[!!U,!!V]};
  const A1=common?U:step(L),B1=common?V:step(R);
  if(!A1||!B1||JSON.stringify(sig(A1))!==JSON.stringify(sig(B1))){
   if(process.env.H452_FORK_OUT)fs.writeFileSync(process.env.H452_FORK_OUT,JSON.stringify([L,R],(_,v)=>typeof v==="bigint"?String(v):v));
   console.log(JSON.stringify({firstStructuralFork:aligned,macro:String(logical),firstSkipDifference,
      before:[detail(L),detail(R)],after:[A1?sig(A1):null,B1?sig(B1):null]}));found=true;break;
  }
  logical+=common?U.ms:1n;L=A1;R=B1;
 }
 if(!found)console.log(JSON.stringify({noStructuralForkWithinAligned:limit,macro:String(logical),firstSkipDifference}));
}
console.log(JSON.stringify({preparedOnly:true,results},null,2));

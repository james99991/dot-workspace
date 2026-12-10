"use strict";
// Reproduce matching quotient vectors and distinguish literal access to
// the differing widths from mere matching of accelerated schedules.
// Arguments: model directory, donor json at -2, +2, +4, call cap.
const fs=require("node:fs"),path=require("node:path"),A=require("node:assert/strict");
const dir=path.resolve(process.argv[2]);
const {step}=require(path.join(dir,"h452-frontier-big.cjs"));
const {skipCountOnly:skip}=require(path.join(dir,"h452-fast-counted.cjs"));
const D=process.argv.slice(3,6).map(f=>JSON.parse(fs.readFileSync(f,"utf8")));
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

const start=Number(process.argv[6]??132805), cap=Number(process.argv[7]??450), depth0=Number(process.argv[8]??516);
const kind=a=>!a?"literal":a.ffour?"ffour":a.apacket?"ap":a.aodd?"ao":a.along?"al":"B";
function check(d,label) {
 let s=init(d,0);
 for(let i=0;i<start;i++) s=skip(s)??step(s);
 let q=[],phase=[],time=0n,j=start,counts=[0,0,0,0],first=[],latest=null;
 for(let k=0;k<cap;k++){
  const depth=depth0-k, data={k,j,depth};
  try {
   const L=s.l.slice(4),p=s.r[3][1], a=(s.l[1][1]-8n)/2n,
     b=(p-14n)/2n, z=s.l[3][1]-5n;
   A.equal(s.q,1);
   A.deepEqual(s.l.slice(0,4),[["O",3n],["W",2n*a+8n],["O",2n],["W",z+5n]]);
   A(a>=0n&&b>=3n&&z>=0n);
   A.deepEqual(s.r.slice(0,4),[["O",1n],["Z",1n],["O",1n],["W",2n*b+14n]]);
   const W=s.r.filter(([tag])=>tag==="W").map(([,w])=>w).slice(1);
   A(depth>=1&&depth<W.length);
   const payload=W[depth-1]-2n, unit=4n**BigInt(depth);
   const markQ=Number(payload/unit),periods=Math.floor(markQ/4), expectedNext=Number((payload/(unit/4n))%16n);
   Object.assign(data,{markQ,periods,expectedNext});
   A(markQ>=0&&markQ<=15);
   const expected=[[],[0],[0,8],[0,8,34]][periods], num=[7,15,41,49][periods];
   let fee=BigInt(periods*16);
   const after=W.map((w,i)=>{
    A(w>=2n&&w%2n===0n);
    const v=i+1===W.length?w+fee:w-fee;
    if(v<2n)throw Error("other width underpaid at full-bank index "+(i+1));
    fee*=4n; return v;
   });
   const rel=BigInt(periods)*(72n*4n**BigInt(W.length)-19n)+BigInt(num-periods);
   let actual=0n, skipped=[];
   for(let i=0;i<num;i++){
    const step0=skip(s);
    if(step0){A.equal(kind(step0),"B");skipped.push(i)}
    actual+=step0?.ms??1n;s=step0??step(s);A(s);
   }
   Object.assign(data,{skipped});
   A.deepEqual(skipped,expected);
   A.equal(actual,rel);
   const left=[
    [["O",3n],["W",2n*b+14n],["O",2n],["W",2n*a+8n],["O",2n],["W",z+5n],...L],
    [["O",3n],["W",2n*b+10n],["O",2n],["W",2n*a+7n],["Z",1n],["W",z+5n],...L],
    [["O",3n],["W",2n*b+6n],["O",2n],["W",2n*a+6n],["O",2n],["W",1n],["Z",1n],["W",z+3n],...L],
    [["O",3n],["W",2n*b+2n],["O",2n],["W",2n*a+5n],["Z",1n],["W",1n],["Z",1n],["W",z+3n],...L],
   ];
   A.equal(s.q,1); A.deepEqual(s.l,left[periods]);
   A.deepEqual(s.r,[["O",1n],["Z",1n],["O",1n],["W",after[0]],
     ...after.slice(1).flatMap(w=>[["O",2n],["W",w]])]);
   const next=Number((after[depth-1]-2n)/(unit/4n)); A.equal(next,expectedNext);
   counts[periods]++;q.push(markQ);phase.push([j,markQ,periods]);time+=rel; if(first.length<12) first.push(data);latest=data;j+=num;
  } catch(e) {return {label,matched:k,counts,first,latest,phase,elapsed:String(time),failure:data,error:String(e).slice(0,300),prepared:true};}
 }
 return {label,matched:cap,counts,first,latest,phase,elapsed:String(time),prepared:true,finalLeft:s.l.map(([tag,w])=>[tag,String(w)]),finalRight:s.r.map(([tag,w])=>[tag,String(w)])};
}
for(const [d,label] of [[D[0].base,"base"],[D[2].other,"plus4"]]) console.log(JSON.stringify(check(d,label)));

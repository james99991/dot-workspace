"use strict";
const A=require("node:assert/strict"),crypto=require("node:crypto");
const base=process.argv[2]??".",fs=require("node:path");
const f=require(fs.resolve(base,"f368-replay.cjs")),x=require(fs.resolve(base,"f368-x-preimage.cjs"));
const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
const bits=k=>(1n<<BigInt(k))-1n;
const R=require("./f368-adaptive-suffix.cjs").closureAdaptive(309);
A.equal(R.capped,false);
const roster=R.roster, set=new Set(roster);
A.equal(hash(JSON.stringify([...roster].sort())),"d7311c7954aa990601748495b37dc73738b5ca2c528e569f3016b0654e7d7719");
const bad=[],firstExit=[],newBad=[];
const inbound=new Map(roster.map(s=>[s,[]]));
let complete=0,pending=0;
for(const s of roster){
 let t=s,M=0;
 for(let r=0;r<=310;r++){
  const q=f.norm(false,t);
  if(!q){
    bad.push({s,r,t});
    if(r>=310)newBad.push({s,r,t});
  }else if(!set.has(q.suffix)){
    firstExit.push({s,r,target:q.suffix});
    A(r>=310);
  }else if(r<310){
    const m=q.lead.length,e=M+m+1,L=[...q.lead].reduce((z,b)=>(z<<1n)^BigInt(b==="V"),0n) ^ (bits(M+1)<<BigInt(m));
    inbound.get(q.suffix).push({s,r,L,e});complete++;
  }
  if(r===310)break;
  const p=f.norm(true,t);A(p&&/^U+$/.test(p.lead));M+=p.lead.length;t=p.suffix;pending++;
 }
}
const targets=bad.filter(i=>i.r<=309);
A.equal(complete,464*310-7);
A.equal(pending,464*310);
A.equal(targets.length,7);
A.equal(targets.filter(x=>x.r===303).length,1);
A.equal(targets.filter(x=>x.r===307).length,6);
A.equal(new Set(targets.filter(x=>x.r===307).map(x=>x.t)).size,1);
A(firstExit.length>0);
const cert=[];
for(const u of targets){
 const targets=inbound.get(u.s);
 const ex=targets.map(k=>{
   const P=x.preimage(k,1n<<BigInt(u.r),u.r+1);
   const full=k.L===bits(k.e);
   if(full) {
     const B=x.changeBasis(1n<<BigInt(512-(k.e%512)))&bits(u.r+2);
     A.equal(((B^(B<<BigInt(u.r+1)))&bits(u.r+2))<<BigInt(k.r),P.residue);
   }
   // Check both the least representative and another tape in the same cylinder.
   for(const H of [0n,1n]) {
     let v=x.changeBasis(P.residue^(H<<BigInt(P.bits))), s=k.s;
     for(const phase of [...Array(k.r).fill(true),false,...Array(u.r).fill(true)]){
       const w=f.polyStep(v,s); A(w&&w.pending===phase); v=w.P; s=w.suffix;
     }
     A.equal(f.polyStep(v,s),null);
   }
   return {s:k.s,r:k.r,e:k.e,full,modulus:P.bits,Xhex:P.residue.toString(16),degree:P.residue.toString(2).length-1};
 });
 const min=Math.min(...ex.map(x=>x.r)), max=Math.max(...ex.map(x=>x.r));
 cert.push({s:u.s,sourceHash:hash(u.s),r:u.r,incoming:targets.length,min,max,leastDegree:Math.min(...ex.map(x=>x.degree)),predecessors:ex});
}
// A small incoming valuation can actually lead into the other fatal
// basin. Check an exact witness both with the grammar and literally.
const selected=cert.flatMap(u=>u.predecessors.map(p=>({p,u}))).find(({p,u})=>p.r===1&&u.r===307);
A(selected);
A.equal(cert.flatMap(u=>u.predecessors).length,98);
const startP=x.changeBasis(BigInt("0x"+selected.p.Xhex)),startS=selected.p.s;
let P=startP,s=startS;
for(const kind of [true,false,...Array(307).fill(true)]){
 const t=f.polyStep(P,s);A(t&&t.pending===kind);P=t.P;s=t.suffix;
}
A.equal(f.polyStep(P,s),null);
const machine=f.prepare(startP,startS),cap=75000000;
while(machine.ticks<cap&&f.transition(machine)){}
A(machine.ticks<cap&&machine.q===3&&machine.ones.has(machine.head));
A.equal(machine.ticks,5281027);A.equal(machine.head,-3465);
const witness={initialDegree:startP.toString(2).length-1,source:startS,initialValuation:1,
 laterValuation:307,ordinaryTicks:machine.ticks,head:machine.head,queried:"D1",notBlank:true};
console.log(JSON.stringify({grammar:"adaptive F368 closed suffix graph to 309 except exact fatal pairs",complete,pending,witness,failed:targets.length,
 firstOutsideRoster:Math.min(...firstExit.map(x=>x.r)),exitsBelow310:firstExit.filter(x=>x.r<310),symbolicFirstFailureCut:cert,notBlankVerdict:true},null,2));

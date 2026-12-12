"use strict";
const A=require("node:assert/strict");
const {code,exhaustive,turnDomain,turnAudit,turnSearch}=require("./h452-direction-saturation.cjs");
const helper=require("node:fs").existsSync(__dirname+"/f368-outer-preimage.cjs")?".":"../f368-stack";
const {accept}=require(helper+"/f368-outer-preimage.cjs");
const {move,word,domain}=require("./h452-gate-preimage.cjs");
const tape=code.replaceAll("_","").match(/.{3}/g);
const tile="11000",stamp="11011",cap="10010";
function trim(z){return {...z,L:z.L.replace(/0+$/,""),R:z.R.replace(/0+$/,"")};}
const dom=turnDomain(false),clamped=turnDomain(true);
let prepared=0,steps=0,maxSegments=0,clampedPrepared=0;
for(let n=0;n<55;n++)for(const L of ["","1","101001","0000001"])for(const R of ["","01","110011","0000001"]){
 const src=tile.repeat(n)+cap+L; let z={q:3,x:src[0],L:src.slice(1),R};
 let revs=0,prev="L",valid=true;const time=15*n+6;
 for(let i=0;i<time;i++){
  const op=tape[2*z.q+ +z.x];A.notEqual(op,"---");
  if(op[1]!==prev){
   revs++;
   const d=op[1]==="L"?0:1;
   A(accept(dom[d][z.q],word(z)));
   valid &&=accept(clamped[d][z.q],word(z));
  }
  prev=op[1];z=move(z);
 }
 A.deepEqual(trim(z),trim({q:5,x:"0",L,R:"0100"+stamp.repeat(n)+R}));
 A.equal(move(z),null);A.equal(revs,4*n+2);
 prepared++;if(valid)clampedPrepared++;steps+=time;maxSegments=Math.max(maxSegments,revs+1);
}
const raw=domain(true);
let clampedRays=0,clampedPrefixes=0;
for(let n=0;n<55;n++)for(const L of ["","1","101001","0000001"])for(const R of ["","01","110011","0000001"]){
 let z={q:2,x:"0",L:"0"+tile.repeat(n)+cap+L,R:"100"+R};
 const time=15*n+18;
 let revs=0,prev="R";
 for(let i=0;i<time;i++){
  A(accept(raw[z.q],word(z)));
  const op=tape[2*z.q+ +z.x];A.notEqual(op,"---");
  if(op[1]!==prev)revs++;
  prev=op[1];z=move(z);
 }
 A.deepEqual(trim(z),trim({q:5,x:"0",L,R:"0100"+stamp.repeat(n+1)+R}));
 A(accept(raw[z.q],word(z)));A.equal(move(z),null);A.equal(revs,4*n+5);
 clampedRays++;clampedPrefixes+=time+1;
}
const summary=q=>({rounds:q.log.length,last:q.log.at(-1)?.states,
 closed:!!q.closed,error:q.error??null,conflicts:q.conflicts??null});
const options={clamp:true,cap:60000,depth:12,ordered:false};
const small=turnSearch(options);
A(!small.error&&!small.closed);
console.log(JSON.stringify({directionAudit:exhaustive(),turnAudit:turnAudit(),prepared,steps,maxSegments,
 clampedPrepared,clampedRays,clampedPrefixes,small:summary(small),blankVerdict:false}));
if(process.argv[2]==="long"){
 for(const p of [{...options,depth:40},{...options,depth:22,ordered:true},
   {...options,depth:22,ordered:true,k:4,protect:300}])
  console.log(JSON.stringify({settings:p,...summary(turnSearch(p))}));
}

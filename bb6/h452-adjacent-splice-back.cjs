"use strict";
const A=require("node:assert/strict");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function forward([q,x]){
 const op=tab[2*q+Number(x.includes(0))];
 A.notEqual(op,"---");
 const d=op[1]==="R"?1:-1;
 return [op.charCodeAt(2)-65,[...(op[0]==="1"?[-d]:[]),...x.filter(i=>i!==0).map(i=>i-d)]];
}
function ticks(n){let z=[0,[]];while(n--)z=forward(z);return z;}
function isEscape([q,x]){return q===2&&x.includes(0)&&x.includes(1)&&x.includes(2)&&x.every(i=>i>=0);}
function back([q,x]){
 return tab.flatMap((op,i)=>{
  if(op==="---"||op.charCodeAt(2)-65!==q)return [];
  const d=op[1]==="R"?1:-1;
  if((op[0]==="1")!==x.includes(-d))return [];
  return [[i>>1,[...(i&1?[0]:[]),...x.filter(i=>i!==-d).map(i=>i+d)]]];
 });
}
const l=ticks(1475),r=ticks(1137);
const x=[l[0],[...l[1].filter(i=>i<0),...r[1].filter(i=>i>=0)]];
const canonical=process.argv.includes("sort"),key=z=>JSON.stringify([z[0],canonical?[...z[1]].sort((a,b)=>a-b):z[1]]);
let newAt=[x],items=[],seen=new Set(),sizes=[];
while(newAt.length){
 const layer=[];
 for(const a of newAt){const k=key(a);if(seen.has(k))continue;seen.add(k);layer.push(a);items.push(a);}
 if(!layer.length)break;
 const blank=layer.some(([q,x])=>q===0&&x.length===0);
 sizes.push(layer.length);
 if(blank){console.log(JSON.stringify({blank:true,sizes}));process.exit();}
 if(items.length>100000){console.log(JSON.stringify({cap:true,sizes}));process.exit();}
 newAt=layer.flatMap(a=>isEscape(a)?[]:back(a));
}
A(items.every(x=>isEscape(x)||back(x).every(r=>seen.has(key(r)))));
const stats={closed:true,canonical,states:items.length,escapes:items.filter(isEscape).length,maxDepth:sizes.length-1,sizes};
if(process.argv.includes("lean")){
 console.log("import H452AdjacentSplice\nnamespace BB6.H452.AdjacentSplice\nopen BB6.H452.Backward");
 console.log("set_option maxRecDepth 32768\nset_option maxHeartbeats 0");
 console.log("def backwardSet : List ExactPat := ["+items.map(([q,x])=>"⟨."+"ABCDEF"[q]+",["+x.join(",")+"]⟩").join(",\n")+"]");
 console.log(`theorem countedBackwardOK : exactCertOK backwardSet=true := by decide +kernel
theorem countedSpliceIsUnreachable : ¬ Reach (splice (exactCfg originA) (exactCfg originB)) := by
  rw [←exactSplice_correct]
  intro hr
  apply exactCertificateSound backwardSet countedBackwardOK hr mixed (by decide)
  exact ⟨rfl,fun _=>rfl⟩
#print axioms countedSpliceIsUnreachable
end BB6.H452.AdjacentSplice`);
 console.error(JSON.stringify(stats));
}else console.log(JSON.stringify(stats));

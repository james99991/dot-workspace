"use strict";
const A=require("node:assert/strict"), fs=require("node:fs");
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const direct=process.argv[5]==="direct";
const L=process.argv[3], width=Number(process.argv[4]??12);
A([7,8,9,10,11,12].includes(width));
const report=data.reports.find(x=>x.L===L);A(report);
const selected=data.cert.filter(x=>x.L===L&&x.R.length<=width);
const key=JSON.stringify, ids=new Map(), rows=[], edges=[];
for(const c of selected)for(const p of c.patterns){const k=key(p);if(!ids.has(k)){ids.set(k,rows.length);rows.push(p);}}
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g).flatMap((op,i)=>op==="---"?[]:[{from:i>>1,read:String(i%2),to:op.charCodeAt(2)-65,d:op[1]==="R"?1:-1,w:op[0]}]);
for(const [q,ps] of rows){
 const old=table.flatMap(h=>h.to!==q||ps.some(([i,b])=>i===-h.d&&b!==h.w)?[]:[[h.from,[[0,h.read],...ps.filter(x=>x[0]!==-h.d).map(([i,b])=>[i+h.d,b])]]]);
 edges.push(old.map(p=>{const i=ids.get(key(p));A(i!==undefined);return i;}));
}
const bad=new Map(selected.map(x=>[x.R,ids.get(key(x.patterns[0]))]));
const choices=["10011","10110","10111"];
const good=Array.from({length:2**width},(_,i)=>i.toString(2).padStart(width,"0"))
 .filter(w=>choices.some(x=>w.startsWith(x))&&![...bad.keys()].some(x=>w.startsWith(x)));
A.equal(good.length,new Set(report.remaining.map(x=>x.slice(0,width))).size+good.filter(x=>!report.remaining.some(w=>w.startsWith(x))).length);
if(width===12)A.deepEqual(good,report.remaining);
console.error(JSON.stringify({L,width,rows:rows.length,cuts:selected.length,remaining:good.length}));
const bit=x=>x==="1"?"true":"false";
const list=(x,f=String)=>"["+x.map(f).join(",")+"]";
const arr=(x,f)=>"#"+list(x,f);
const pat=([q,ps])=>"⟨."+"ABCDEF"[q]+","+list(ps,([i,x])=>"("+i+","+bit(x)+")")+"⟩";
const pos=i=>i<0?"("+i+")":i;
console.log(`import H452DeepGateSupport
import H452GateRightPrefix
${direct?"import DeepShort"+L:""}
namespace BB6.H452.DeepGate.L${L}
open BB6.H452.Backward BB6.H452.DeepGate BB6.H452.GateRightPrefix
set_option maxHeartbeats 0
set_option maxRecDepth 8192`);
function chunks(name,a,f,type){
 for(let i=0;i<a.length;i+=32)console.log("private def "+name+(i/32)+" : Array "+type+" := "+arr(a.slice(i,i+32),f));
 return arr(Array.from({length:Math.ceil(a.length/32)},(_,i)=>name+i));
}
let root;
if(!direct){
const pp=chunks("p",rows,pat,"Pat"),ee=chunks("e",edges,r=>list(r),"(List Nat)");
console.log("private def pats : Pats := "+pp+"\nprivate def edges : Edges := "+ee);
const parts=[];
for(let i=0;i<rows.length;i+=16){
 let n=Math.min(16,rows.length-i),name="c"+i;
 parts.push({name,i,n});
 console.log("private theorem "+name+" : (List.range' "+i+" "+n+").all (checkRow pats edges "+rows.length+") = true := by decide");
}
function check(l,r){
 if(l+1===r)return parts[l];
 const m=(l+r)>>1,a=check(l,m),b=check(m,r),name="c"+l+"_"+r;
 console.log("private theorem "+name+" : (List.range' "+a.i+" "+(a.n+b.n)+").all (checkRow pats edges "+rows.length+") = true := mergeChecks (f := checkRow pats edges "+rows.length+") (i := "+a.i+") (m := "+a.n+") (n := "+b.n+") "+a.name+" "+b.name);
 return {name,i:a.i,n:a.n+b.n};
}
root=check(0,parts.length);
}
const lcs=[...L].reverse().map((b,j)=>[j+1-L.length,b]);
for(const [w,id] of bad){
 const pcs=lcs.concat([...w].map((b,j)=>[j+1,b]));
 const names=pcs.map(([i])=>i<=0?"hL"+(-i):"hR"+i);
 console.log(`private theorem cut${w} {T : Int → Bool} (hr : Reach ⟨.C,T⟩)
    ${pcs.map(([i,b],j)=>"("+names[j]+" : T "+pos(i)+" = "+bit(b)+")").join(" ")} : False := by
  ${direct?"apply r"+w+"Absent hr":"apply exclusion pats edges "+rows.length+" "+root.name+" hr "+id+" (by decide)"}
  change patternHolds (${pat(rows[id])}) ⟨.C,T⟩
  refine ⟨rfl, ?_⟩
  intro pt hit
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hit
  rcases hit with ${pcs.map(()=>"rfl").join("|")} <;> assumption`);
}
console.log("def Allowed (T : Int → Bool) : Prop := "+list(Array.from({length:width},(_,i)=>"T "+(i+1)))+" ∈ "+list(good,w=>list([...w],bit)));
console.log(`theorem rightNecessary {T : Int → Bool} (hr : Reach ⟨.C,T⟩) (hC : cAllowed T)
    ${lcs.map(([i,b])=>"(hL"+(-i)+" : T "+pos(i)+" = "+bit(b)+")").join(" ")} : Allowed T := by`);
function go(w,indent){
 const sp=" ".repeat(indent),rs=Array.from({length:w.length},(_,i)=>"hR"+(i+1));
 if(bad.has(w)){
   console.log(sp+"exact False.elim (cut"+w+" hr "+lcs.map(([i])=>"hL"+(-i)).concat(rs).join(" ")+")");
 } else if(!choices.some(t=>t.startsWith(w)||w.startsWith(t))) {
   console.log(sp+"simp [cAllowed,"+rs.join(",")+"] at hC");
 } else if(w.length===width){
   A(good.includes(w),w);console.log(sp+"simp [Allowed,"+rs.join(",")+"]");
 } else {
   console.log(sp+"cases hR"+(w.length+1)+" : T "+(w.length+1));
   for(const v of ["0","1"]){console.log(sp+"case "+bit(v)+" =>");go(w+v,indent+2);}
 }
}
go("",2);
console.log("#print axioms rightNecessary\nend BB6.H452.DeepGate.L"+L);

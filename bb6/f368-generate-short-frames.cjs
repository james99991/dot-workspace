"use strict";
const A=require("node:assert/strict");
const g=require("./f368-fatal-product-graph.cjs").graph();
const {exactPre}=require("./f368-success-preimage.cjs");
const {image,product,complement,nfa,determinize}=require("./f368-regular-quotient.cjs");
const {minimize,commonWord}=require("./f368-outer-preimage.cjs");
const prior=require("./f368-extended-fatal-guard.json"),
 framed=require("./f368-framed-connector-guard.json"),
 higher=require("./f368-separator-j6-candidate.json"),
 fresh=require("./f368-short-halt-literal-guard.json"),cap=60000;
const uni=(a,b)=>minimize(product(a,b,(p,q)=>p||q));
const bad=uni(uni(uni(prior,framed),higher),fresh);
function padded(d,cap){
 const a=nfa(cap*4),s=a.id();d.t.forEach(()=>a.id());a.edge(s,"0",s);a.edge(s,"",1);
 const f=a.id();a.a[f]=true;a.edge(f,"0",f);
 d.t.forEach((v,p)=>{v.forEach((q,b)=>a.edge(p+1,"01#"[b],q+1));if(d.a[p])a.edge(p+1,"",f);});
 return minimize(determinize(a,[s],cap));
}
const b=padded(bad,cap), read=(d,q,w)=>w.reduce((s,v)=>d.t[s][v],q);
const safe=minimize(product(g.allow,b,(a,x)=>a&&!x));
A.deepEqual(safe.t[1],[1,1,1]);A(!safe.a[1]);



A.equal(b.t[0][0],0);A(b.a.every((v,p)=>!v||b.a[b.t[p][0]]));
function and(d,e){return minimize(product(d,e,(x,y)=>x&&y));}
const cons=(make)=>{
 const rows=[],index=new Map();
 function id(v){
  const k=v.join(",");
  if(!index.has(k)){index.set(k,rows.length);rows.push({v,kids:null});}
  return index.get(k);
 }
 const roots=make(id,rows);
 return {rows,roots};
};
const dual=cons((id,rows)=>{
 const roots=[id([0,0,0])];
 for(const r of rows){
   const [q,p,s]=r.v;A.equal(safe.a[q],g.allow.a[p]&&!b.a[s]);
   r.kids=[0,1,2].map(x=>id([safe.t[q][x],g.allow.t[p][x],b.t[s][x]]));
 }
 return roots;
});
const prove=cons((id,rows)=>{
 const roots=g.entries.map(([s,w])=>id([s,0,read(b,0,w)]));
 for(const r of rows){
   const [s,q,p]=r.v;
   if(q===1){r.kids=[];continue;}
   if(g.final[s]&&safe.a[q])A(!b.a[read(b,p,g.final[s])]);
   r.kids=g.edges[s].map(([x,s2,w])=>id([s2,safe.t[q][x],read(b,p,w)]));
 }
 return roots;
});
const rev=s=>[...s].reverse().map(Number), nums=s=>[...s].map(Number);
const uniq=xs=>[...new Set(xs)];
const jump=(qs,w)=>uniq(qs.map(q=>read(safe,q,w)));
const adv=qs=>uniq([...qs,...jump(qs,[0]),...jump(qs,[1])]);
function shape(qs,depth){
 const layers=[];
 if(depth===null){let q=adv(qs);while(q.length!==qs.length){qs=q;q=adv(qs);}return {qs,end:qs,layers};}
 for(let i=0,q=qs;i<depth;i++){q=adv(q);layers.push(q);}
 return {qs,layers,end:layers.at(-1)??qs};
}
const cases=[];
for(const [n,x,L,R,short] of [[19,0,"011","10101101",false],
  [33,0,"00011","10101010110",false],[63,1,"00011","10101110100",false],
  [33,0,"00011","1010101011",true],[63,1,"00011","101011101",true]]){
 const limits=short?[[R.length,null]]:n===63?[[null,null]]:[[14,null],[16,18],[19,10],[null,4]];
 for(const [k,[rr,ll]] of limits.entries()){
  if((rr!==null&&rr<R.length)||(ll!==null&&ll<L.length))continue;
  const r=shape([0],rr===null?rr:rr-R.length),
   link=[...rev(R),2,x,...nums(L)], l=shape(jump(r.end,link),ll===null?ll:ll-L.length);
  let z=uniq(l.end), old=0;while(z.length!==old){old=z.length;z=uniq([...z,...jump(z,[0])]);}
  A(z.every(q=>!safe.a[q]));
  cases.push({tag:"f"+n+(short?"s":"b")+k,n,k,r,l,rr,ll,L,R,link,z});
 }
}
if(process.argv[2]==="cases"){console.log(JSON.stringify(cases.map(({n,k,tag,rr,ll,L,R})=>({n,k,tag,rr,ll,L,R}))));process.exit(0);}
if(process.argv[2]==="audit"){console.log(JSON.stringify({banned:bad.t.length,padded:b.t.length,safe:safe.t.length,
 agreement:dual.rows.length,exclusion:prove.rows.length,boxes:cases.map(({tag,r,l,z})=>[tag,r.end.length,l.end.length,z.length])}));process.exit(0);}
const list=(xs,f=String)=>"["+xs.map(f).join(",")+"]",array=(xs,f=String)=>"#"+list(xs,f),
 tuple=(...a)=>"⟨"+a.join(",")+"⟩";
const shard=(v,f=String)=>array(Array.from({length:Math.ceil(v.length/32)},(_,i)=>v.slice(32*i,32*i+32)),b=>array(b,f));
const dfa=(d)=>"pack "+d.t.length+" "+shard(d.t,v=>array(v))+" "+shard(d.a);
function dfaDefs(name,d) {
 const rows=Array.from({length:Math.ceil(d.t.length/32)},(_,i)=>d.t.slice(32*i,32*i+32));
 const acc=Array.from({length:Math.ceil(d.a.length/32)},(_,i)=>d.a.slice(32*i,32*i+32));
 const a=rows.map((r,i)=>"private def "+name+"Block"+i+" : Array (Array Nat) := "+array(r,v=>array(v)));
 const b=acc.map((r,i)=>"private def "+name+"Accept"+i+" : Array Bool := "+array(r));
 return [...a,...b,"def "+name+" : CompactDFA := pack "+d.t.length+" "+
  array(rows.map((_,i)=>name+"Block"+i))+" "+array(acc.map((_,i)=>name+"Accept"+i))].join("\n");
}
const row=(r)=>tuple(tuple(...r.v),list(r.kids));
function tableProof(tag,s,check){
 const slices=Array.from({length:Math.ceil(s.rows.length/24)},(_,i)=>[24*i,Math.min(24,s.rows.length-24*i)]);
 const chunks=slices.map(([a,n],i)=>"private theorem "+tag+"Slice"+i+" :\n    (List.range' "+a+" "+n+").all ("+check+" "+tag+"Rows)=true := by decide").join("\n\n");
 const joins=[];
 function merge(lo,hi) {
  if(hi-lo===1)return tag+"Slice"+lo;
  const mid=(lo+hi)>>1, l=merge(lo,mid),r=merge(mid,hi);
  const a=slices[lo][0], split=slices[mid][0], end=slices[hi-1][0]+slices[hi-1][1], name=tag+"Join"+lo+"_"+hi;
  joins.push("private theorem "+name+" : (List.range' "+a+" "+(end-a)+").all ("+check+" "+tag+"Rows)=true := @mergeChecks ("+check+" "+tag+"Rows) "+a+" "+(split-a)+" "+(end-split)+" "+l+" "+r);
  return name;
 }
 const whole=merge(0,slices.length);
 const blocks=Array.from({length:Math.ceil(s.rows.length/64)},(_,i)=>s.rows.slice(i*64,i*64+64));
 function join(v){if(v.length===1)return v[0]; const cut=Math.floor(v.length/2);return "("+join(v.slice(0,cut))+" ++ "+join(v.slice(cut))+")";}
 const data=blocks.map((b,i)=>"private def "+tag+"Data"+i+" : Array Row := "+array(b,row)).join("\n");
 return data+"\n\ndef "+tag+"Rows : Rows := "+tuple(s.rows.length,array(blocks.map((_,i)=>tag+"Data"+i)))+"\n\n"+chunks+
 "\n\n"+joins.join("\n\n")+
 "\n\nprivate theorem "+tag+"Checked : (List.range "+tag+"Rows.size).all ("+check+" "+tag+"Rows)=true := by\n"+
 "  rw [List.range_eq_range']\n  exact "+whole+"\n";
}
const header=[
"import F368CompactProduct","import F368FatalProductCertificate","",
"namespace BB6.F368.ShortFramesCertificate","open BB6.F368.FiniteProduct (Row Model Follows)","open BB6.F368.CompactProduct",
"open BB6.F368.FatalProductCertificate (allowed model)","","set_option maxHeartbeats 9000000","set_option maxRecDepth 12000","",
 "private theorem mergeChecks {p : Nat → Bool} {s m n : Nat}",
 "    (L : (List.range' s m).all p = true) (R : (List.range' (s + m) n).all p = true) :",
 "    (List.range' s (m+n)).all p = true := by",
 "  rw [← List.range'_append_1, List.all_append, L, R]",
 "  rfl","",
"def bannedSize : Nat := "+b.t.length,dfaDefs("banned",b),dfaDefs("safe",safe),"",
tableProof("agree",dual,"agreeRow safe (asCompact allowed) banned"),tableProof("guard",prove,"prunedRow safe banned model"),
"def guardRoots : List Nat := "+list(prove.roots)];
const tail=[
"private theorem guardRootsChecked : zipped guardRows model.entries guardRoots (start banned)=true := by decide","",
"theorem wordSafeIff (w : List Nat) (A : ∀ b∈w,b∈[0,1,2]) :",
"    safe.accept (safe.read 0 w)=(allowed.accept (allowed.read 0 w) && !banned.accept (banned.read 0 w)) :=",
"  agreeRead agreeChecked ⟨0,by decide,by decide⟩ A","",
"private theorem guardSink (b : Nat) (H : b∈[0,1,2]) : safe.next 1 b=1 := by",
"  simp at H",
"  rcases H with rfl|rfl|rfl <;> rfl","",
"theorem noWordOutput {s t : Nat} {pre ins outs after : List Nat}",
"    (entry : (s,pre)∈model.entries) (path : Follows model s ins outs t)",
"    (exit : model.exits.getD t none=some after)",
"    (alpha : ∀ b∈ins,b∈[0,1,2]) (root : safe.accept (safe.read 0 ins)=true) :",
"    banned.accept (banned.read 0 (pre++outs++after))=false :=",
"  prunedModelExclusion (by unfold prunedCheck; rw [guardRootsChecked,guardChecked]; rfl) guardSink rfl",
"    entry path exit alpha root","",
"theorem padRoot : banned.next 0 0=0 := by decide",
"theorem padEnd : (List.range bannedSize).all",
"    (fun q => !banned.accept q || banned.accept (banned.next q 0))=true := by decide",
"theorem bannedOutside {q : Nat} (H : ¬q<bannedSize) : banned.accept q=false := packedReject H","","#print axioms wordSafeIff",
"#print axioms noWordOutput","end BB6.F368.ShortFramesCertificate"];
const stages=cases.flatMap(c=>[
 ...[["Right",c.r],["Left",c.l]].flatMap(([suffix,d])=>[
   "def "+c.tag+suffix+" : List Nat := "+list(d.qs),
   "def "+c.tag+suffix+"Layers : List (List Nat) := "+list(d.layers,q=>list(q)),
   "def "+c.tag+suffix+"End : List Nat := "+list(d.end)
 ]),
 "def "+c.tag+"Link : List Nat := "+list(c.link),
 "def "+c.tag+"Zeros : List Nat := "+list(c.z)
]);
tail.splice(tail.length-1,0,...stages);
console.log([...header,...tail].join("\n"));

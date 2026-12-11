"use strict";
const A=require("node:assert/strict");
const {canon,tagged,longTagged,qualifiedTagged,product,complement,nfa,determinize,image,singleton,directImage}=require("./f368-regular-quotient.cjs");
const {specialize,minimize,commonWord,accept,encode,decoder}=require("./f368-outer-preimage.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const seed=encode("0","","101"),empty={t:[[0,0,0]],a:[false]};
function language(parts,cap,pad=true){
 const n=nfa(cap*4),s=n.id();
 if(pad)n.edge(s,"0",s);
 let q=s;
 for(const p of parts){
  if(typeof p==="string"){
   const r=n.id();n.edge(q,p,r);q=r;
  }else if(p.star)n.edge(q,p.star,q);
  else if(p.anyBits){n.edge(q,"0",q);n.edge(q,"1",q);}
  else throw Error("invalid token");
 }
 if(pad)n.edge(q,"0",q);
 n.a[q]=true;
 return minimize(determinize(n,[s],cap));
}
const via=(msg)=>JSON.stringify(msg);
function rawCheck(w,stop=false){
 const u=decoder(w),h=episode(u.x,u.L,u.R),c=tape(u.x,u.L,u.R);
 for(let j=0;j<h.clock;j++)A(transition(c));
 if(stop)A(c.q===3&&c.ones.has(c.head)&&!transition(c));
 else{
  A(!h.hit);
  A.deepEqual(sides(c),{x:h.x,L:h.L,R:h.R});
  A.equal(directImage(w),encode(h.x,h.L,h.R));
 }
 return h.clock;
}
function ancestry(label,parts,cap,depth,haltOnly){
 const useTags=process.env.F368_TAGGED==="1",useFast=process.env.F368_PREFAST==="1",dom=useTags?(process.env.F368_QUALIFIED==="1"?qualifiedTagged(cap):process.env.F368_LONG_FLAT==="1"?longTagged(cap):tagged(cap)):canon;
 const bad1=minimize(specialize(empty,cap));
 const target=language(parts,cap);
 let d=minimize(product(dom,target,(a,b)=>a&&b));
 if(haltOnly)d=minimize(product(d,bad1,(a,b)=>a&&b));
 const guard=minimize(product(dom,bad1,(a,b)=>a&&!b));
 const steps=[];
 for(let i=0;i<=depth;i++){
  const w=commonWord(d,d);
  if(w===null)return {label,parts,haltOnly,steps,emptyAt:i};
  A(!accept(d,seed),label+": blank appears in ancestor");
  steps.push({n:d.t.length,w});
  if(i===depth)break;
  let next;
  if(useFast){
   const q=exactPre(d,dom,cap);
   next=q.dfa;steps.at(-1).product=q.nodes;steps.at(-1).live=q.live;
  }else{
  // Canonicalize output target without restricting zero padding of the
  // transducer image. Re-add both pads only around already canonical
  // accepted target words.
  const n=nfa(cap*4),q=n.id();
  d.t.forEach(()=>n.id());
  n.edge(q,"0",q);n.edge(q,"",1);
  // A fresh final state prevents output padding from re-entering the
  // canonical target DFA after the first time its input is accepted.
  const end=n.id();n.a[end]=true;n.edge(end,"0",end);
  d.t.forEach((v,p)=>{
   v.forEach((q,b)=>n.edge(p+1,["0","1","#"][b],q+1));
   if(d.a[p])n.edge(p+1,"",end);
  });
  const pad=minimize(determinize(n,[q],cap));
  const pre=specialize(pad,cap,guard);
  // Guarded specialize returns guard \ Pre, not Pre.
  next=minimize(product(guard,pre,(a,b)=>a&&!b));
  }
  const u=commonWord(next,next);
  if(u!==null){
   rawCheck(u);
   A(accept(d,directImage(u)));
  }
  d=next;
 }
 return {label,parts,haltOnly,steps};
}
const cases=[
 ["Q-ray-33",["101110",{star:"101110"},"1#01010001010001010001010001010110101"]],
 ["Q-ray-wide",["101110",{star:"101110"},"1#01010001",{anyBits:true}]],
 ["Q-ray-wider",["101110",{star:"101110"},"1#0",{anyBits:true}]],
 ["P-ray-left",["1",{star:"01"},"#010100010101"]],
 ["P-ray-wide",["1",{star:"01"},"#01010001",{anyBits:true}]],
 ["P-ray-head-one",["1",{star:"01"},"#11100010101"]],
 ["cut-8-exact",["101010101110110101#01010110101"]],
 ["cut-10-lineage",["101010101011101101011010101110101#0"]],
 ["cut-10-parametric",["1",{star:"01"},"011101101011010101110101#0"]],
 ["cut-24-lineage",["1010101010101010101010111011010101110101#01010101010100010101"]],
 ["cut-24-parametric",["1",{star:"01"},"0111011010101110101#01010101010100010101"]],
 ["cut-24-open-tail",["1",{star:"01"},"0111011010101110101#01010101010100010101",{anyBits:true}]],
 ["cut-8-open-left",["101010101110110101#01010110101",{anyBits:true}]],
 ["cut-8-open-ends",[{anyBits:true},"1110110101#01010110101",{anyBits:true}]],
 ["rich-8-broad",["101110101#011",{anyBits:true}]],
 ["rich-12-lineage",["1010101010101011010101110101#010100010101"]]
];
if(require.main===module){
 for(const [label,parts] of cases){
  if(process.argv[4]&&!label.startsWith(process.argv[4]))continue;
  const cap=Number(process.argv[2]??50000), depth=Number(process.argv[3]??18);
  for(const haltOnly of label.includes("lineage")||label.includes("parametric")||label.includes("open-tail")?[false]:[true]){
   try{console.log(via(ancestry(label,parts,cap,depth,haltOnly)));}
   catch(e){if(!/ cap$/.test(e.message))throw e;console.log(via({label,cap,error:e.message}));}
  }
 }
}
module.exports={ancestry};

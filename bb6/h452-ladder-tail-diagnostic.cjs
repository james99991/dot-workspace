"use strict";
// This diagnostic tests exact backward unfolding, not a closed proof.
const helper=require("node:fs").existsSync(__dirname+"/f368-regular-quotient.cjs")?".":"../../f368-stack";
const {product,complement,nfa,determinize}=require(helper+"/f368-regular-quotient.cjs");
const {commonWord,accept}=require(helper+"/f368-outer-preimage.cjs");
const {minimize}=require((helper==="."?".":"..")+"/h452-dfa-kernel.cjs");
const {domain,pre,cylinder}=require((helper==="."?".":"..")+"/h452-gate-preimage.cjs");
const cap=100000;
const meet=(a,b)=>minimize(product(a,b,(p,q)=>p&&q)),or=(a,b)=>minimize(product(a,b,(p,q)=>p||q)),minus=(a,b)=>meet(a,complement(b));
const dom=domain(false);
dom[2]=minus(minus(dom[2],cylinder([[0,0],[3,0],[8,0],[-1,1]])),cylinder([[0,0],[4,0],[-1,1]]));
const empty={t:[[0,0,0]],a:[false]};
const n=nfa(cap),s=n.id(),p=n.id(),e=n.id();
const side=process.argv[2]??"right",k=Number(process.argv[3]??4);
if(!["left","right"].includes(side)||!Number.isInteger(k)||k<0||k>8)throw Error("usage: script left|right width(0..8)");
if(side==="right"){n.edge(s,"0",s); n.edge(s,"1",s); n.edge(s,"001#00",p);}
else {n.edge(s,"0",s);for(let i=0;i<2**k;i++) n.edge(s,i.toString(2).padStart(k,"0")+"001#00",p);}
n.edge(p,"11000",p); n.edge(p,"10010",e);
if(side==="left"){n.edge(e,"0",e);n.edge(e,"1",e);n.a[e]=true;}
else {
  let q=e; n.a[q]=true;
  for(let i=0;i<k;i++){let t=n.id();n.edge(q,"0",t);n.edge(q,"1",t);q=t;n.a[q]=true;}
  n.edge(q,"0",q);
}
const goal=minimize(determinize(n,[s],cap));
let G=Array(6).fill(empty);G[2]=goal;
for(let i=0;i<60;i++){
 const preds=pre(G,dom,cap);
 const left=preds.map((d,q)=>commonWord(d,complement(G[q])));
 const blank=accept(G[0],"#0");console.error(JSON.stringify({i,left,blank,states:G.map(d=>d.t.length)}));
 if(blank)break;
 if(left.every(x=>x===null)){console.log(JSON.stringify(G));break;}
 G=G.map((d,q)=>or(d,preds[q]));
}

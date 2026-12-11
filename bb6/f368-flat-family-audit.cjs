"use strict";
const A=require("node:assert/strict");
const {transition}=require("./f368-replay.cjs");
const {tape,sides}=require("./f368-two-sweep.cjs");
const {episode}=require("./f368-wide-gate.cjs");
const {nfa,determinize,product,tagged,longTagged,qualifiedTagged,complement}=require("./f368-regular-quotient.cjs");
const {exactPre}=require("./f368-success-preimage.cjs");
const {commonWord,minimize}=require("./f368-outer-preimage.cjs");
const P="101",W="1101",alt=k=>"01".repeat(k);
const tails=["","1","1010011","1001000010101101","11111111"];
let cases=0,moves=0;
function audit(k,r,U,x,ell){
 const j=x==="0"?k+3+ell:k+2,n=k+4;
 const z={x,L:x==="0"?alt(ell)+"001"+U:"1"+U,R:P+alt(k)+W+(r===0?"":P+alt(r-1))};
 const c=tape(z.x,z.L,z.R),clock=2*n+(r?15:17)+12*j;
 for(let i=0;i<clock;i++)A(transition(c));
 A.equal(c.q,0);
 const target={x:"0",L:U,R:P+alt(j+1+r)};
 A.deepEqual(sides(c),target);
 const p=episode(z.x,z.L,z.R);
 A(!p.hit);A.equal(p.clock,clock);A.deepEqual({x:p.x,L:p.L,R:p.R},target);
 cases++;moves+=clock;
}
for(let k=1;k<=12;k++)for(let r=0;r<12;r++)for(const U of tails){
 for(let ell=0;ell<5;ell++)audit(k,r,U,"0",ell);
 audit(k,r,U,"1",0);
}
const cap=50000,dom=tagged(cap);
function prefix(w){
 const n=nfa(cap),s=n.id(),e=n.id();
 n.edge(s,w,e);n.edge(e,"0",e);n.edge(e,"1",e);n.a[e]=true;
 return minimize(product(dom,determinize(n,[s],cap),(a,b)=>a&&b));
}
const m=exactPre(prefix("10101#0"),dom,cap);
A.equal(commonWord(m.dfa,m.dfa),null);
const r=exactPre(prefix("101110101#011"),dom,cap),p=prefix("10101#000011");
A.equal(commonWord(r.dfa,complement(p)),null);
A.equal(commonWord(p,complement(r.dfa)),null);
const big=longTagged(cap),tight=qualifiedTagged(cap),denied=product(big,tight,(a,b)=>a&&!b);
const q=exactPre(denied,big,cap);
A.notEqual(commonWord(denied,denied),null);
A.equal(commonWord(q.dfa,q.dfa),null);
const c=tape("0","0011","101011101");
for(let i=0;i<75;i++)A(transition(c));
A.deepEqual(sides(c),{x:"0",L:"1",R:P+alt(5)});
for(let i=75;i<112;i++)A(transition(c));
A(c.q===3&&c.ones.has(c.head)&&!transition(c));
console.log(JSON.stringify({cases,moves,preparedStop:112,
 wholeModel:{newGuard:{product:q.nodes,productive:q.live},shortFlat:{product:m.nodes,productive:m.live},earlyRich:{product:r.nodes,productive:r.live,exactParent:"10101#000011(0|1)* intersect tagged"}}}));

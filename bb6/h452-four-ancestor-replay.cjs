// Independent full four-block ancestry replay. First checkpoint and final
// A can be separately matched on the real blank tape.
const assert=require("node:assert/strict");
const {step}=require("./h452-frontier.cjs");
const tm="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const A=0, C=2, E=4;
function exec(q,cell,t){
 const s=new Set(cell); let hd=0;
 for(let i=0;i<t;i++){
   const j=tm[2*q+Number(s.has(hd))];
   assert.notEqual(j,"---");
   if(j[0]==="1")s.add(hd);else s.delete(hd);
   hd+=j[1]==="R"?1:-1;
   q=j.charCodeAt(2)-65;
 }
 return {q,cell:[...s].map(i=>i-hd).sort((a,b)=>a-b)};
}
function physical({q,l,r}){
 const bits=L=>L.map(([k,a])=>({O:"1",Z:"0",W:"011"})[k].repeat(a)).join("");
 const sides=[bits(l),bits(r)];const sep=+(q<=1);
 const cell=[];
 for(let i=0;i<sides[0].length;i++)if(sides[0][i]==="1")cell.push(0-(i+sep));
 for(let i=0;i<sides[1].length;i++)if(sides[1][i]==="1")cell.push(i+1-sep);
 return {q,cell:cell.sort((a,b)=>a-b)};
}
const inputs=[
  [8420451,101,100,1002,98,39,2,[["O",2]]],
  [null,3,20,42,2,1,2,[]],
  [null,5,20,48,4,9,7,[["O",3]]],
  [null,7,24,44,2,7,1,[["O",2]]],
  [null,9,30,50,12,8,7,[["Z",3],["W",2],["O",1]]],
];
for(const [start,v,x,y,z,k,b,L] of inputs) {
 const Q=[["Z",2],["W",b],...L], tag=[["W",k],...Q];
 let s={q:C,l:[["W",v+2],["Z",1],["W",2],["O",1],...tag],r:[["O",1],["W",x+1],["O",2],["W",y],["O",2],["W",z]]};
 let literal=physical(s), elapsed=0;
 if(start!==null)assert.deepEqual(exec(A,[],start),literal);
 for(let i=1;i<=2883;i++) {
   s=step(s);assert(s);
   literal=exec(literal.q,literal.cell,s.k);
   assert.deepEqual(literal,physical(s));
   elapsed+=s.k;
   if(i===591){
     assert.equal(s.q,E);assert.deepEqual(s.l,[["O",3],...tag]);
     assert.deepEqual(s.r,[["W",2],["O",2],["W",v+1],["O",2],["W",x-2],["O",2],["W",y-8],["O",2],["W",z+32]]);
   }
   if(i>=591&&s.q===E){
     assert.notDeepEqual(s.l,[["Z",1],["O",1],...tag]);
     assert.notDeepEqual(s.l,[["O",1],["Z",1],["O",1],...tag]);
   }
 }
 assert.equal(s.q,A);assert.deepEqual(s.l,[["O",1],["W",k+1],...Q]);
 assert.deepEqual(s.r,[["O",1],["Z",1],["W",v],["O",2],["W",x-10],["O",2],["W",y-40],["O",2],["W",z+160]]);
 if(start!==null) {
   assert.equal(start+elapsed,9184507);
   assert.deepEqual(exec(A,[],start+elapsed),literal);
 }
}
console.log("H452: literal 2,883-macro four-block ancestries agree from one blank checkpoint and four prepared sources");

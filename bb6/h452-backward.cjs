// Exhaust exact predecessor cylinders. Unspecified positions are unknown,
// not zero. Coordinates are always relative to the head.
"use strict";
const assert=require("node:assert/strict");
const table="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
const incoming=Array.from({length:6},()=>[]);
table.forEach((op,i)=>{
  if(op==="---")return;
  incoming[op.charCodeAt(2)-65].push({control:i>>1,read:i&1,write:Number(op[0]),
    old:op[1]==="R"?-1:1});
});
const key=p=>JSON.stringify([p.q,[...p.cells].sort((a,b)=>a[0]-b[0])]);
function predecessors(p){
  const rs=[];
  for(const a of incoming[p.q]){
    const known=p.cells.get(a.old);
    if(known!==undefined&&known!==a.write) continue;
    const c=new Map();
    for(const [i,b] of p.cells) if(i!==a.old)c.set(i-a.old,b);
    c.set(0,a.read);
    rs.push({q:a.control,cells:c});
  }
  return rs;
}
function rejectsBlank(p){
  return p.q!==0||[...p.cells.values()].some(v=>v===1);
}
function certificate(start,budget=1000){
  const seen=new Map([[key(start),start]]), widths=[];
  let layer=[start];
  while(layer.length>0){
    const next=[];
    for(const s of layer){
      assert(rejectsBlank(s),"the unconstrained tail admits a blank predecessor");
      for(const p of predecessors(s)){
        const k=key(p);
        if(!seen.has(k)){seen.set(k,p);next.push(p);}
        assert(seen.size<=budget,"budget exhausted: not a certificate");
      }
    }
    widths.push(next.length);layer=next;
  }
  for(const p of seen.values())
    for(const q of predecessors(p))assert(seen.has(key(q)));
  return {patterns:seen.size,widths};
}

function exactBack(p){
  return incoming[p.q].flatMap(a=>{
    if(p.ones.includes(a.old)!==Boolean(a.write))return [];
    return [{q:a.control,ones:[...(a.read?[0]:[]),
      ...p.ones.filter(i=>i!==a.old).map(i=>i-a.old)]}];
  });
}
function escape(p){
  return p.q===2&&p.ones.every(i=>i>=0)&&[0,1,2].every(i=>p.ones.includes(i));
}
function exactFixtureCertificate(){
  const target={q:2,ones:[-7,-5,-4,-2,-1,1,3,4]};
  const ekey=p=>JSON.stringify([p.q,p.ones.slice().sort((a,b)=>a-b)]);
  const seen=new Map([[ekey(target),target]]);
  const queue=[target], cut=[];
  for(let j=0;j<queue.length;j++){
    const p=queue[j];
    assert(p.q!==0||p.ones.length>0);
    if(escape(p)){cut.push(p);continue;}
    for(const n of exactBack(p)){
      const k=ekey(n);
      if(!seen.has(k)){seen.set(k,n);queue.push(n);}
      assert(seen.size<=122,"unexpectedly unclosed exact preimage");
    }
  }
  assert.equal(seen.size,122);
  assert.deepEqual(cut,[{q:2,ones:[0,1,2,4,6,9,10]}]);
  console.log("Exact C-return fixture: 122 predecessors including the cut in the unbounded escape domain");
}

if(require.main===module){
  const C=2, pattern=xs=>({q:C,cells:new Map(xs)});
  const certs=[
    [pattern([[0,0],[3,0],[8,0],[-1,1]]),16,[2,3,1,1,2,3,3,0]],
    [pattern([[0,0],[4,0],[-1,1]]),8,[2,3,2,0]],
    [pattern([[0,0],[3,0],[6,1],[-1,1]]),12,[2,3,1,1,2,1,1,0]],
  ];
  for(const [pat,patterns,widths] of certs){
    const checked=certificate(pat);
    assert.deepEqual(checked,{patterns,widths});
    console.log("Backward-closed, blank excluded",Object.fromEntries(pat.cells),checked);
  }
  const left="01101101",right="10011";
  const physical=new Map();
  [...left].forEach((b,j)=>physical.set(-j,Number(b)));
  [...right].forEach((b,j)=>physical.set(j+1,Number(b)));
  for(const [i,b] of certs[0][0].cells)assert.equal(physical.get(i)??0,b);
  exactFixtureCertificate();
}
module.exports={predecessors,certificate};

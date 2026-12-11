"use strict";
// Exact predecessor cylinders of coarse raw physical hazard windows.
// A finite exhausted closure excludes that window from blank; a cap
// is explicitly inconclusive. The targets are supersets of the exact
// pair-stack guard shapes (deep tape left unspecified).
const A=require("node:assert/strict");
const table="1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD".replaceAll("_","").match(/.{3}/g);
const inv=[[],[],[],[],[],[]];
for(let i=0;i<12;i++){
 const w=table[i];
 if(w!=="---")inv[w.charCodeAt(2)-65].push({q:i>>1,s:String(i&1),w:w[0],d:w[1]==="R"?1:-1});
}
function back({q,lo,b},e){
 const p=-e.d;
 if(p>=lo&&p<lo+b.length){
  const c=b[p-lo];
  if(c!=="?"&&c!==e.w)return null;
  b=b.slice(0,p-lo)+e.s+b.slice(p-lo+1);
 }else if(p<lo){
  b=e.s+"?".repeat(lo-p-1)+b;lo=p;
 }else b=b+"?".repeat(p-lo-b.length)+e.s;
 return {q:e.q,lo:lo+e.d,b};
}
const key=s=>s.q+":"+s.lo+":"+s.b;
function bfs(targets,cap){
 const layerStats=[],q=[],seen=new Set();let idx=0,lastD=-1,maxWidth=0;
 for(const t of targets){q.push({...t,d:0});seen.add(key(t));}
 while(idx<q.length&&q.length<cap){
  const t=q[idx++];maxWidth=Math.max(maxWidth,t.b.length);
  if(t.d!==lastD){lastD=t.d;layerStats.push(0);}layerStats[lastD]++;
  if(t.q===0&&!t.b.includes("1"))return {hitBlank:true,complete:true,nodes:q.length,lastD,maxWidth};
  for(const e of inv[t.q]){
   const u=back(t,e);
   if(u===null||seen.has(key(u)))continue;
   seen.add(key(u));q.push({...u,d:t.d+1});
  }
 }
 return {hitBlank:false,complete:idx===q.length,nodes:q.length,expanded:idx,lastD,maxWidth,layerStats};
}
if(require.main===module){
 A(bfs([{q:1,lo:-1,b:"1"}],20).hitBlank);
 const cap=Number(process.argv[2]??200000);
 const tests=[
  ["AL odd-zero",[{q:0,lo:-3,b:"01101"}]],
  ["FL with odd pair at zero length index one",[{q:5,lo:-5,b:"0110010"}]],
  ["CR with odd pair at zero length index one",[{q:2,lo:-5,b:"011000"}]],
  ["raw D1",[{q:3,lo:0,b:"1"}]],
 ];
 for(const [name,T] of tests)console.log(JSON.stringify({name,...bfs(T,cap)}));
}
module.exports={bfs,back};

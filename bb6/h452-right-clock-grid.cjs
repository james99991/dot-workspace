"use strict";
const prefixCorrelations=process.argv.includes("--prefix-correlations");
const {step,start}=require("./h452-frontier.cjs");
const LT=[[0,1],[2,3],[4,6],[5,7],[4,6],[4,6],[5,7],[5,7]],RT=[[0,1],[2,3],[4,5],[6,7],[4,4],[4,4],[8,9],[2,10],[11,12],[2,13],[14,7],[15,16],[17,13],[6,7],[18,19],[4,20],[17,4],[15,16],[11,21],[2,13],[4,4],[17,13]];
function dfa(side,left){
 let x=0,A=left?LT:RT;
 for(let j=side.length-1;j>=0;j--){
  const [t,d]=side[j];
  if(t==="W"){for(let j=0;j<(left?1:Math.min(d,2));j++)x=A[A[A[x][1]][1]][0]; }
  else{
   const n=t==="Z"?Math.min(d,left?2:5):left?Math.min(d,3):d<=2?d:3+(d-3)%2;
   for(let j=0;j<n;j++)x=A[x][Number(t==="O")];
  }
 }
 return x;
}
const acceptance=[[0,2127433,0,2626048,0,0,3112907,2626048],[2634250,69665,8192,3749419,2635402,2634370,3740194,4028267],[2101760,2626050,2626048,2626050,2626048,2626048,2626048,2626178],null,[64,16448,16448,16448,16448,16448,16448,16448],[131072,133380,131072,395520,131072,131072,444741,395520]];
const guard=({q,l,r})=>!!((acceptance[q][dfa(l,true)]>>dfa(r,false))&1);
const assert=require("node:assert/strict");
const is=(r,i,t,k)=>r[i]?.[0]===t&&(k===undefined||r[i][1]===k);
const zw=(r,i)=>is(r,i,"Z",1)&&is(r,i+1,"W");
const head=r=>is(r,0,"O")&&r[0][1]>=3&&zw(r,1);
const behind=r=>r.some(([t],i)=>t==="W"&&is(r,i+1,"O")&&r[i+1][1]>=2&&zw(r,i+2));
const wide=s=>head(s.r)||behind(s.r);
const precursor=s=>s.q===1&&is(s.r,0,"W",1)&&zw(s.r,1);
const pure=r=>r.every((x,i)=>!(x[0]==="Z"&&is(r,i+1,"O")));
const canon=r=>!(r.at(-1)?.[0]==="Z")&&r.every(([t],i)=>t!==r[i+1]?.[0]&&!(t==="Z"&&is(r,i+1,"O")&&r[i+1][1]>=2));
const rightWords=[[]], rightTokens=[["O",1],["O",2],["O",3],["O",4],["O",5],["Z",1],["Z",2],["Z",3],["W",1],["W",2],["W",3]];
function extend(t,depth){
 if(canon(t)&&t.length)rightWords.push(t);
 if(depth===5)return;
 for(const a of rightTokens){
  if(t.at(-1)?.[0]===a[0]||(t.at(-1)?.[0]==="Z"&&a[0]==="O"&&a[1]>=2))continue;
  extend([...t,a],depth+1);
 }
}
extend([],0);
const lefts=[[],[["O",1]],[["O",2]],[["O",3]],[["O",4]],[["O",1],["W",1]],[["O",3],["W",2]],[["O",1],["Z",1],["O",1]],[["O",3],["Z",1],["O",1]],[["Z",1],["W",1]],[["W",1]],[["W",2],["O",1]],[["O",2],["W",2]],[["O",1],["W",1],["O",2]]];
let tests=0,fresh=0,precursors=0;
for(const q of [0,1,2,4,5])for(const l of lefts)for(const r of rightWords){
 if(q===1&&is(r,0,"Z")||q===2&&(!is(r,0,"O")||is(r,0,"O",2)||is(l,0,"O")&&l[0][1]>2)||
    q===4&&!is(r,0,"W")||q===5&&!is(l,0,"O",1)&&!is(l,0,"O",3))continue;
 if(!pure(r)&&!(q===1&&is(r,0,"O",1)&&is(r,1,"Z",1)&&is(r,2,"O",1)&&pure(r.slice(3)))&&
     !(q===5&&is(l,0,"O",1)&&is(r,0,"Z",1)&&is(r,1,"O",1)&&pure(r.slice(2))))continue;
 const s={q,l,r};if(!guard(s))continue;
 const u=step(s);if(!u)continue;
 tests++;
 if(wide(u)&&!wide(s)){assert(precursor(s),JSON.stringify({s,u}));fresh++;}
 if(precursor(s)){assert(u.q===2&&head(u.r));precursors++;}
}
console.log(JSON.stringify({rightWords:rightWords.length,tests,fresh,precursors}));

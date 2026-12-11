"use strict";
// Exact inverse counter relation ranged over the unknown Middle predecessor's d.
// A node represents {(a+da*i,d+dd*i) | 0 <= i <= len}.
const A=require("node:assert/strict");
const mod=(a,b)=>(a%b+b)%b;
function clip(s,n,m){return {
 a:s.a+s.da*n,d:s.d+s.dd*n,da:s.da*m,dd:s.dd*m,len:(s.len-n)/m,word:s.word,lastR:s.lastR
};}
function atLeast(s,c,dc,bound){
 if(c>=bound)return s;
 if(dc===0n)return null;
 const n=(bound-c+dc-1n)/dc;
 return n<=s.len?clip(s,n,1n):null;
}
function congruence(s,c,dc,r,m){
 let out=[];
 for(let n=0n;n<m&&n<=s.len;n++)if(mod(c+dc*n,m)===r)
   out.push(clip(s,n,m));
 // Equivalent residue class for all parameter values: preserve compactness.
 if(dc%m===0n)return out.length?[s]:[];
 return out;
}
function high(s){
 s=atLeast(s,s.d,s.dd,3n);
 if(!s)return [];
 return congruence(s,s.d,s.dd,1n,2n).map(v=>{
  const d=(v.d-3n)/2n, dd=v.len===0n?0n:v.dd/2n;
  A(v.len===0n||v.dd%2n===0n);
  return {...v,a:v.a+d+2n,d,da:v.da+dd,dd,word:"H"+v.word};
 });
}
function far(s){
 s=atLeast(s,s.a,s.da,6n);
 if(!s)return [];
 return congruence(s,s.a,s.da,2n,4n).map(v=>{
  const a=(v.a-6n)/4n,da=v.len===0n?0n:v.da/4n;
  A(v.len===0n||v.da%4n===0n);
  return {...v,a,d:v.d+3n*a,da,dd:v.dd+3n*da,word:"F"+v.word};
 });
}
// A known even d>2 cannot have High or reset as predecessor. While
// A=a+2 is divisible by 4, every Far inverse divides A by 4 and d
// increases by A-A/4-6. Preserve the entire integer progression.
function forcedFarTower(s){
 if(s.d<=2n||s.d%2n!==0n||(s.len>0n&&s.dd%2n!==0n))return null;
 let z=s.a+2n,delta=s.len===0n?0n:s.da,k=0n;
 while(z%4n===0n&&delta%4n===0n&&z>=8n){z/=4n;delta/=4n;k++;}
 if(k===0n)return null;
 return { ...s,a:z-2n,da:delta,d:s.d+(s.a+2n)-z-6n*k,
   dd:s.len===0n?0n:s.dd+s.da-delta,word:"F".repeat(Number(k))+s.word };
}
function outputs(a,d){
 const out=[];
 if(d===1n&&a>=4n&&a%2n===0n){
  const n=(a-4n)/2n;
  if(n%3n!==0n)out.push({a:n,d:n,da:0n,dd:0n,len:0n,word:"",lastR:"E"});
 }
 if((d===1n||d===2n)&&a>=6n&&a%4n===2n){
  const x=(a-6n)/4n,start=x+d,limit=3n*x;
  for(let k=0n;k<6n;k+=2n){
   const z=start+k;
   if(z<=limit&&z%3n!==0n)out.push({a:x,d:z,da:0n,dd:6n,len:(limit-z)/6n,word:"",lastR:"M"});
  }
 }
 return out;
}
function resetPred(a,d,{cap=1000000,maxWord=Infinity,fromClock=0n,jump=true,rejectAuthentic=null}={}){
 const q=outputs(a,d),pred=new Map();
 let visited=0,stoppedByDepth=0,cut=0,towers=0,farInTowers=0,authenticPruned=0;
 while(q.length&&visited<cap){
  const s=q.pop();visited++;
  // Only for the authentic-ancestry mode. Keep ordinary prepared
  // reset enumeration exact and do not collapse parameter intervals.
  if(rejectAuthentic&&s.len===0n&&rejectAuthentic(s.a,s.d)){
   authenticPruned++;continue;
  }
  if(s.a+s.d+(s.da+s.dd)*s.len<fromClock){cut++;continue;}
  for(const phase of [1n,2n]){
   const num=phase-s.d;
   if(num<0n)continue;
   if(s.dd===0n){
    if(num!==0n)continue;
    A(s.len===0n||s.da===0n,"d is strictly increasing on a non-singleton family");
   }else if(num%s.dd!==0n||num/s.dd>s.len)continue;
   const x=s.a+s.da*(s.dd===0n?0n:num/s.dd);
   // All genuine successful counter outputs with d=1 or d=2 reset
   // have even a, but Far can also output d=1 or d=2. Only collect
   // an immediate previous reset if it has a possible E/M parent.
   if(outputs(x,phase).length||x===1n&&phase===1n){
    const k=x+","+phase;
    if(!pred.has(k))pred.set(k,{a:x,d:phase,word:s.word+s.lastR});
   }
  }
  if(s.word.length>=maxWord){stoppedByDepth++;continue;}
  if(jump){
   const t=forcedFarTower(s);
   if(t&&t.word.length<=maxWord){q.push(t);towers++;farInTowers+=t.word.length-s.word.length;continue;}
  }
  for(const t of high(s)) q.push(t);
  for(const t of far(s)) q.push(t);
 }
 return {pred,visited,cut,authenticPruned,towers,farInTowers,capped:q.length,stoppedByDepth,complete:q.length===0&&stoppedByDepth===0};
}
function fullStep(a,d){
 if(a>=d+2n)return [a-d-2n,2n*d+3n,"H"];
 if(a===d+1n)return null;
 if(a===d)return [2n*a+4n,1n,"E"];
 if(d>=3n*a+1n)return [4n*a+6n,d-3n*a,"F"];
 return [4n*a+6n,(d-a)%2n===0n?2n:1n,"M"];
}
const checkRoute=(x,y,w)=>{
 for(const z of w){const t=fullStep(x,y);A.equal(t?.[2],z);[x,y]=t;}
 return [x,y];
};
function selfTest(){
 const bound=1000,fw=new Map();
 for(let a=1n;a<=BigInt(bound);a++)for(const d of [1n,2n]){
  if((a!==1n||d!==1n)&&!outputs(a,d).length)continue;
  let x=a,y=d,w="";
  while(x+y<=BigInt(bound)){
   const t=fullStep(x,y);if(!t)break;
   const z=t[2];w+=z;[x,y]=t;
   if(z==="M"||z==="E"){
    const K=x+","+y;
    if(x+y<=BigInt(bound)){
     if(!fw.has(K))fw.set(K,new Map());
     fw.get(K).set(a+","+d,w);
    }
    break;
   }
  }
 }
 let count=0,nodes=0,edges=0;
 for(let a=1n;a<=BigInt(bound);a++)for(const d of [1n,2n]){
   if(a+d>BigInt(bound))continue;
   const inv=resetPred(a,d);
   A(inv.complete);
   const basic=resetPred(a,d,{jump:false});
   A(basic.complete);
   A.deepEqual([...inv.pred.keys()].sort(),[...basic.pred.keys()].sort());
   const out=fw.get(a+","+d)||new Map();
   A.deepEqual([...inv.pred.keys()].sort(),[...out.keys()].sort(),a+","+d);
   for(const [k,v] of inv.pred){A.equal(out.get(k),v.word);A.deepEqual(checkRoute(v.a,v.d,v.word),[a,d]);}
   nodes+=inv.visited;count++;edges+=out.size;
 }
 console.log(JSON.stringify({exhaustiveTargets:count,exactEdges:edges,symbolicNodes:nodes}));
}
const json=(r)=>JSON.stringify(r,(_,s)=>typeof s==="bigint"?String(s):s);
if(require.main===module){
 selfTest();
 for(const h of [2n,3n,4n,7n,10n,16n,20n]){
  const d=1n,a=8n*(1n<<h)-d-5n-h;
  const inv=resetPred(a,d,{cap:1500000,maxWord:100});
  console.log(json({anchor:[a,d],terminalHighs:h,...inv,pred:[...inv.pred.values()]}));
 }
}
module.exports={resetPred,outputs,checkRoute,fullStep,clip,high,far,forcedFarTower};

// Finite discrimination only: find prepared failures and authentic head examples.
// Tables below are the 8/22-state pinned H452 guards from H452.lean.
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
// Finite check on the saturated DFA, for any of the 22 deeper states.
const rightW=x=>RT[RT[RT[x][1]][1]][0];
for(let r=0;r<22;r++)for(let a=1;a<=2;a++)for(let b=1;b<=2;b++){
 let x=RT[r][1];
 for(let k=0;k<a;k++)x=rightW(x);
 x=RT[x][1];
 for(let k=0;k<b;k++)x=rightW(x);
 if(x!==2&&x!==4)throw Error("unexpected W/O1/W/O state "+x);
 for(let l=0;l<8;l++)if((acceptance[0][l]>>x)&1)throw Error("A admitted W/O1/W/O");
}
const is=(s,i,t,n)=>s[i]?.[0]===t&&(n===undefined||s[i][1]===n);
const X=(l,i)=>is(l,i,"Z",1)&&is(l,i+1,"O",1);
const J=(l,i)=>is(l,i,"W")&&l[i][1]%2===1&&is(l,i+1,"O");
const forbidden=l=>l.map(([t,d],i)=>[
  t==="Z"&&d>=2&&is(l,i+1,"O",1),
  X(l,i)&&X(l,i+2),
  t==="Z"&&J(l,i+1)
]).reduce((u,row)=>u.map((x,j)=>x||row[j]),[false,false,false]);
function candidate(s){
 const {q,l,r}=s;
 const ro=is(r,0,"O"), lo=is(l,0,"O"), n=lo?l[0][1]:0;
 if(q===0&&(!lo||n%2!==1||n>=3&&!is(r,0,"O",1)))return false;
 if(q===1&&(lo&&ro&&r[0][1]>1||n>=3&&!is(r,0,"O",1)||is(l,0,"Z")&&!(ro&&r[0][1]>1)||is(l,0,"W")&&!ro))return false;
 if(q===2&&(n>=3||is(l,0,"Z")||!ro))return false;
 if(q===4&&!is(r,0,"W"))return false;
 if(q===5&&(!lo||n%2!==1||ro))return false;
 // Earlier proved conditional right-language on the A/F short branch.
 if((q===0||q===5)&&n>3)return false;
 const xo = r.flatMap(([t,k],j)=>t==="Z"&&is(r,j+1,"O")?[j]:[]);
 if(xo.length>1||xo.some(j=>!X(r,j)||!((q===5&&j===0&&n===1)||(q===1&&j===1&&is(r,0,"O",1)))))return false;
 // Derived under the first-obstruction prefix hypotheses; used here only
 // to discriminate candidate inductions, not to assert an all-time bound.
 if(prefixCorrelations){
  if(q===1&&is(l,0,"O",1)&&is(l,1,"W",1)&&is(l,2,"O"))return false;
  if(q===1&&is(l,0,"O",2)&&X(l,1)&&ro)return false;
  const prefixWord=is(l,0,"O",1)&&X(l,1)&&is(l,3,"W",1)&&is(l,4,"O");
  if(prefixWord&&(q===0&&!is(r,0,"W")||q===5))return false;
 }
 return guard(s);
}
function sides(depth,top=[]){
 const ans=top.at(-1)?.[0]!=="Z"?[top]:[];
 if(depth>0)for(const tag of ["O","W","Z"])if(tag!==top.at(-1)?.[0])
 for(let n=1;n<=4;n++)if(!(top.at(-1)?.[0]==="Z"&&tag==="O"&&n>1))ans.push(...sides(depth-1,[...top,[tag,n]]));
 return ans;
}
const U=(s,i)=>is(s,i,"W",1)&&is(s,i+1,"O")&&s[i+1][1]%2===1;
function payload(l,i){
return [is(l,i,"O",2)&&X(l,i+1),is(l,i,"O",3)&&X(l,i+1),is(l,i,"O",2)&&U(l,i+1),X(l,i)&&U(l,i+2),is(l,i,"O",1)&&X(l,i+1)&&U(l,i+3)];
}
const wordScope=process.argv.includes("--word-scope");
const wordSupport=process.argv.includes("--word-support");
const allOdd=process.argv.includes("--all-odd-word-scope");
const trialExtra=process.argv.includes("--trial-support");
const scopeMatch=(l,i)=>allOdd?is(l,i,"W")&&l[i][1]%2===1&&oddOnes(l,i+1):U(l,i);
const oddOnes=(l,i)=>is(l,i,"O") && l[i][1]%2===1;
const evenWord=(l,i)=>is(l,i,"W")&&l[i][1]%2===0&&oddOnes(l,i+1);
// Finite evaluator for the two exact, coupled entry languages.
function evenGrowthKind(s){
 const {q,l,r}=s;
 if(q===0&&is(l,0,"O",1)&&is(l,1,"W")&&l[1][1]%2===1&&oddOnes(l,2)
     &&is(r,0,"W")&&r[0][1]%2===1&&is(r,1,"O"))return "coupledA";
 if(q!==2||!is(l,0,"O",2))return null;
 let i=1;
 while(i<l.length){
  if(is(l,i,"O",2)&&is(l,i+1,"Z",1)&&evenWord(l,i+2))return "sweepEWrite";
  let j=i;
  if(is(l,j,"O",1))j++;
  if(X(l,j)&&(evenWord(l,j+2)||is(l,j+2,"Z",1)&&evenWord(l,j+3)))return "sweepCPop";
  if(is(l,i,"W"))i++;
  else if(is(l,i,"O",1)&&is(l,i+1,"W"))i+=2;
  else break;
 }
 return null;
}
function beforeBothOddKind(s){
 const {q,l,r}=s;
 if(q===0&&is(l,0,"O",1)&&is(r,0,"O",1)&&is(r,1,"W")&&r[1][1]%2===1&&is(r,2,"O")){
  if(X(l,1)&&evenWord(l,3))return "A_F_X";
  if(is(l,1,"W")&&(l[1][1]>=2||!oddOnes(l,2)))return "A_F_W";
  return "A_right_only";
 }
 if(q===2&&is(l,0,"O",2)&&is(l,1,"W")&&is(l,2,"O")){
  const n=l[2][1],k=l[1][1];
  if(!(n===4&&evenWord(l,3)||n>=5&&n%2===1))return null;
  if(is(r,0,"O")&&r[0][1]>=2&&k%2===0)return "C_one_strip";
  if(is(r,0,"O",1)&&is(r,1,"W")&&is(r,2,"O")&&(k+r[1][1])%2===0)return "C_one_strip";
 }
 return null;
}
function wordSupportBad(s){
 const {q,l,r}=s;
 for(let i=0;i<l.length;i++) if(is(l,i,"Z")&&oddOnes(l,i+2)){
  if(l[i][1]>=2&&(allOdd?evenWord(l,i+1):is(l,i+1,"W",2)))return [i,"Zlong_Weven_odd"];
  if(!allOdd&&l[i][1]===1&&is(l,i+1,"W",3))return [i,"Z1_W3_odd"];
 }
 if((q===0||q===5)&&oddOnes(l,0)&&
    (allOdd?evenWord(l,1):is(l,1,"W",2)&&oddOnes(l,2)))return [1,"AF_Weven_odd"];
 if(q===1&&is(l,0,"O",2)&&scopeMatch(l,1)&&is(r,0,"O"))return [1,"B_O2_odd_OR"];
 if(trialExtra){
  if(q===1&&evenWord(l,0)&&!is(r,0,"O",1))return [0,"B_Weven_odd_rightLong"];
  if(q===4&&is(l,0,"O",2)&&is(l,1,"Z",1)&&evenWord(l,2))return [2,"E_O2_Z1_Weven_odd"];
 }
 return null;
}
function bad(s){
 if(wordScope){
  for(let i=0;i<s.l.length;i++) if(scopeMatch(s.l,i)){
   const top=s.l[0];
   const ok=s.q===4?i===0:
     i===1&&top?.[0]==="O"&&((s.q===0||s.q===5)?[1,3].includes(top[1]):top[1]===2);
   if(!ok)return [i,"U_odd"];
  }
  return wordSupport?wordSupportBad(s):null;
 }
 for(let i=0;i<s.l.length;i++){
  const p=payload(s.l,i);
  for(let j=0;j<p.length;j++)if(p[j] && !(i===0&&(
    ((j===0||j===2)&&(s.q===1||s.q===2))||(j===1&&(s.q===0||s.q===5))
  )))return [i,j];
 }
 return null;
}
const L=sides(4).filter(l=>!forbidden(l).some(Boolean)),R=sides(3);
const keys=new Set();let hit=0,tested=0;
for(const l of L)for(const r of R)for(const q of [0,1,2,4,5]){
 const s={q,l,r};if(!candidate(s)||bad(s))continue;
 tested++;
 const t=step(s);if(!t||!guard(t))continue;
 const f=bad(t);
 if(f){
  hit++;
  const key=[q,t.q,...f].join(",");
  if(!keys.has(key)){keys.add(key);console.log(JSON.stringify({s,t,f}));}
 }
}
console.log({prefixCorrelations,wordScope,wordSupport,allOdd,trialExtra,tested,hit});

const sample=Number(process.argv.slice(2).find(x=>!x.startsWith("--"))??200000);
if(!Number.isSafeInteger(sample)||sample<1)throw Error("positive safe-integer sample required");
let s=start(),ticks=1;const freq={},topByMode={},firstBuried=[];
let maxBLeft=0;
for(let i=0;i<sample;i++){
 if(s.q===1&&is(s.l,0,"O"))maxBLeft=Math.max(maxBLeft,s.l[0][1]);
 for(let j=0;j<s.l.length;j++){
  const p=payload(s.l,j);
  for(let k=0;k<p.length;k++)if(p[k]){
   const key=[s.q,j,k].join("/");
   freq[key]=(freq[key]??0)+1;
   if(j===0)topByMode[key]??={i,ticks,s};
   else if(firstBuried.length<3)firstBuried.push({i,ticks,j,k,s});
  }
 }
 const next=step(s);if(!next)throw Error("macro stop at "+ticks);ticks+=next.k;s=next;
}
console.log(JSON.stringify({sample,freq,maxBLeft,topByMode,firstBuried}));
if(wordScope){
 const positions={},blocks={},firstViolation=[];
 let state=start(),time=1;
 const exactGrowthFrontier={},beforeBothOdd={};
 for(let i=0;i<sample;i++){
  const precursor=beforeBothOddKind(state);
  if(precursor){
   beforeBothOdd[precursor]??={i,time,state,count:0};
   beforeBothOdd[precursor].count++;
  }
  const g=evenGrowthKind(state);
  if(g){
   exactGrowthFrontier[g]??={i,time,state,count:0};
   exactGrowthFrontier[g].count++;
  }
  const l=state.l;
  for(let j=0;j<l.length;j++){
   if(scopeMatch(l,j)){
    const k=state.q+"/"+j+"/"+(l[j-1]?.join("")??"-")+"/"+l[j+1][1];
    positions[k]=(positions[k]??0)+1;
   }
   if(is(l,j,"Z")&&is(l,j+1,"W")&&is(l,j+2,"O")){
    const k=[l[j][1]===1?"Z1":"Zlong",l[j+1][1]%2?"Wodd":"Weven",
      l[j+1][1]===2?"W2":"other",l[j+2][1]%2?"Oodd":"Oeven"].join("/");
    blocks[k]=(blocks[k]??0)+1;
   }
  }
  if(firstViolation.length===0&&bad(state))firstViolation.push({i,time,state});
  const next=step(state);
  if(!next)throw Error("macro stop at "+time);
  time+=next.k;state=next;
 }
 console.log(JSON.stringify({positions,blocks,firstViolation,exactGrowthFrontier,beforeBothOdd}));
}

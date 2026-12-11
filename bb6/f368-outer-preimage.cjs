"use strict";
const A=require("node:assert/strict");
const {sweep,tape,sides}=require("./f368-two-sweep.cjs");
const {transition}=require("./f368-replay.cjs");
const ALPH=["0","1","#"];
const fused=process.env.F368_FUSED!=="0";
const rev=s=>[...s].reverse().join("");
const trim=s=>s.replace(/0+$/,"");
const encode=(x,L,R)=>rev(R)+"#"+x+L;
function decoder(s){
 const [R,X]=s.split("#");
 return {x:X[0],L:trim(X.slice(1)),R:trim(rev(R))};
}
// D state is packet top (N, P, Q) followed by the pending bits.
// C copies old left; H records the undefined D1 query.
function feed(state,bits,emit){
 const packet=t=>t==="P"?"101":t==="N"?"":"110";
 const put=t=>emit(packet(t));
 for(const b of bits){
  if(state==="H")continue;
  if(state==="C"){emit(b);continue;}
  const t=state[0], w=state.slice(1)+b;
  if(w==="11"){
   if(fused&&t==="S"){
    // Two Q packets preceded this B: leave the older Q in the
    // output and replace the buffered newer Q with P.
    state="P00";continue;
   }
   put(t);
   if(t==="P")emit("01#0");
   else if(t==="Q"||t==="S")emit("1#10");
   else throw new Error("B before any left packet");
   state="C";
  }else if(w.length<3)state=t+w;
  else if(w==="011")state="H";
  else if(w==="010"){put(t);state="P";}
  else if(w.startsWith("10")){put(t);state=t==="P"?"Q":"S";}
  else {
   A(w.startsWith("00"));
   if(fused&&t==="P"){
    // Buffered right 101 becomes 10101 in reverse spatial order,
    // with terminal 101 still buffered. Enter D with virtual !b.
    emit("10");state="P"+(b==="0"?"1":"0");
   }else{put(t);emit("101#"+b);state="C";}
  }
 }
 return state;
}
function step(u){
 let v=sweep(u.x,u.L,u.R),clock=v.clock;
 while(fused&&!v.hit&&v.R.startsWith("10110")){
  v=sweep(v.x,v.L,v.R);clock+=v.clock;
 }
 return {...v,clock};
}
const init=["O",0,"", "N"];
// O copies far R; V takes a reverse-pair data bit; S its 1 starter;
// M reads x; L reads old left. Guess the unique even-aligned zero.
function advance(st,b){
 const [mode,n,last,d]=st;
 if(mode==="O"){
  if(b==="#")return [];
  const copy=[[st,b]];
  if(b==="0")copy.push([["V",0,"","N"],b]);
  return copy;
 }
 let out="",j=d;const emit=w=>{out+=w;};
 if(mode==="V"){
  if(b==="#")return n===2&&last==="0"?[[["M",0,"",d],""]]:[];
  if(n>0)j=feed(d,b==="0"?"01":"00",emit);
  return [[["S",Math.min(n+1,2),b,j],out]];
 }
 if(mode==="S")return b==="1"?[[["V",n,last,d],""]]:[];
 if(b==="#")return [];
 if(mode==="M"){
  j=feed(d,b==="0"?"01":"00",emit);
  return [[["L",0,"",j],out]];
 }
 A(mode==="L");
 j=feed(d,b,emit);return [[["L",0,"",j],out]];
}
function finish(st){
 if(st[0]!=="L")return null;
 let out="";const d=feed(st[3],"000000000000",w=>{out+=w;});
 A(d==="H"||d==="C");
 return {out,hit:d==="H"};
}
function run(word){
 let bag=[[init,""]];
 for(const b of "00"+word)bag=bag.flatMap(([st,s])=>advance(st,b).map(([v,w])=>[v,s+w]));
 const res=bag.flatMap(([st,s])=>{
  const z=finish(st);return z?[z.hit?null:s+z.out]:[];
 });
 A.equal(res.length,1,word);return res[0];
}
function accept(dfa,s){
 let q=0;for(const b of s)q=dfa.t[q][ALPH.indexOf(b)];
 return dfa.a[q];
}
function specialize(dfa, cap, guard=null){
 const prod=[];
 const ids=new Map();
 function intern(st,q){
  // Once a stop is found, the output DFA state does not matter.
  if(st[3]==="H")q=0;
  const key=st.join(",")+":"+q;
  let p=ids.get(key);
  if(p===undefined){p=prod.length;ids.set(key,p);prod.push({st,q,e:[],a:undefined});}
  return p;
 }
 function feedOutput(q,s){
  for(const b of s)q=dfa.t[q][ALPH.indexOf(b)];
  return q;
 }
 function edge(p,b){
  const u=prod[p];const i=ALPH.indexOf(b);
  return u.e[i]??=advance(u.st,b).map(([st,out])=>intern(st,feedOutput(u.q,out)));
 }
 function final(p){
  const u=prod[p];
  if(u.a===undefined){const f=finish(u.st);u.a=!!f&&(f.hit||dfa.a[feedOutput(u.q,f.out)]);}
  return u.a;
 }
 const start=[intern(init,0)].flatMap(p=>edge(p,"0")).flatMap(p=>edge(p,"0"));
 const live=new Set();
 if(guard){
  const adj=guard.t.map(()=>[]), todo=[];
  guard.t.forEach((v,i)=>{for(const q of v)adj[q].push(i);});
  guard.a.forEach((v,i)=>{if(v)todo.push(i);});
  for(let j=0;j<todo.length;j++){
   const q=todo[j];if(live.has(q))continue;live.add(q);
   todo.push(...adj[q]);
  }
 }
 const d=[],seen=new Map();
 function internSet(ps,g){
  if(guard&&!live.has(g)){ps=[];g=-1;}
  const a=[...new Set(ps)].sort((a,b)=>a-b),key=g+":"+a.join(",");
  let q=seen.get(key);
  if(q===undefined){q=d.length;if(q>=cap)throw new Error("determinization cap");seen.set(key,q);d.push([a,g]);}
  return q;
 }
 const t=[],a=[];internSet(start,0);
 for(let i=0;i<d.length;i++){
  const [p,g]=d[i], yes=p.some(final);
  a.push(guard?g!==-1&&guard.a[g]&&!yes:yes);
  t.push(ALPH.map((b,j)=>{
   const h=guard&&g!==-1?guard.t[g][j]:g;
   if(guard&&!live.has(h))return internSet([],h);
   return internSet(p.flatMap(q=>edge(q,b)),h);
  }));
 }
 return {t,a,product:prod.length};
}
function minimize(dfa){
 const {t,a}=dfa;let v=a.map(x=>+x);
 for(;;){
  const map=new Map(),w=[],nt=[],na=[];
  for(let i=0;i<t.length;i++){
   const to=t[i].map(j=>v[j]),key=[v[i],...to].join(",");
   if(!map.has(key)){map.set(key,map.size);nt.push(to);na.push(a[i]);}
   w.push(map.get(key));
  }
  if(w.every((x,i)=>x===v[i])) return {t:nt,a:na};
  v=w;
 }
}
const separate=(A1,B)=>{
 const seen=new Set(), todo=[[0,0,""]];
 for(let i=0;i<todo.length;i++){
  const [a,b,w]=todo[i],key=a+":"+b;
  if(seen.has(key))continue;seen.add(key);
  if(A1.a[a]!==B.a[b])return w;
  for(let j=0;j<3;j++)todo.push([A1.t[a][j],B.t[b][j],w+ALPH[j]]);
 }
 return null;
};
// Whole-language zero-padding check (not enumeration of tape words).
function auditPadding(dfa){
 A.equal(dfa.t[0][0],0);
 const seen=new Set(), todo=[[0,0]];
 for(let i=0;i<todo.length;i++){
  const [q,phase]=todo[i],id=3*q+phase;
  if(seen.has(id))continue;
  seen.add(id);
  if(phase===2)A.equal(dfa.a[q],dfa.a[dfa.t[q][0]]);
  for(let b=0;b<3;b++){
   if(b===2&&phase!==0)continue;
   todo.push([dfa.t[q][b],b===2?1:phase===1?2:phase]);
  }
 }
 return seen.size;
}
function direct(x,L,R,k){
 let u={x,L,R};
 for(let i=0;i<k;i++){u=step(u);if(u.hit)return true;}
 return false;
}
function commonWord(A1,B){
 const seen=new Set(),todo=[[0,0,-1,-1]];
 for(let i=0;i<todo.length;i++){
  const [a,b]=todo[i],key=a+":"+b;
  if(seen.has(key))continue;seen.add(key);
  if(A1.a[a]&&B.a[b]){
   let word="";
   for(let j=i;todo[j][2]>=0;j=todo[j][2])word=ALPH[todo[j][3]]+word;
   return word;
  }
  for(let j=0;j<3;j++)todo.push([A1.t[a][j],B.t[b][j],i,j]);
 }
 return null;
}
function rawStop(z,k){
 let u=z,clock=0,steps=0;
 while(steps<k&&!u.hit){u=step(u);clock+=u.clock;steps++;}
 A(u.hit);
 const c=tape(z.x,z.L,z.R);
 for(let i=0;i<clock;i++)A(transition(c));
 A(c.q===3&&c.ones.has(c.head)&&!transition(c));
 return {clock,steps};
}
function closureWitness(candidate,cap=120000){
 const seed=encode("0","","101");
 if(!accept(candidate,seed))return {seedMissing:true};
 const bad=specialize({t:candidate.t,a:candidate.a.map(x=>!x)},cap);
 const seen=new Set(), todo=[[0,0,-1,-1]];
 for(let i=0;i<todo.length;i++){
  const [a,b]=todo[i],key=a+":"+b;
  if(seen.has(key))continue;
  seen.add(key);
  if(candidate.a[a]&&bad.a[b]){
   let word="";
   for(let j=i;todo[j][2]>=0;j=todo[j][2])word=ALPH[todo[j][3]]+word;
   return {word,input:decoder(word),output:run(word),productStates:seen.size};
  }
  for(let j=0;j<3;j++)todo.push([candidate.t[a][j],bad.t[b][j],i,j]);
 }
 return {closed:true,productStates:seen.size};
}
// Local family conjectured from actual wide samples: head 0, right
// prefix 1010, first deposited 1, pair bank or guarded leading seam.
// This is an exact DFA for that family; no training or width cap.
const RIGHT9=[[1,2],[1,1],[3,1],[1,4],[3,5],[3,6],[7,1],[1,8],[3,6]];
function right9(R){
 let s=0;for(const b of trim(R))s=RIGHT9[s][+b];
 return s===4||s===8;
}
function back9(mask,b){
 if(mask===-2&&b==="0")return -2;
 if(mask===-2)mask=(1<<4)|(1<<8);
 let out=0;
 for(let s=0;s<9;s++)if((mask>>RIGHT9[s][+b])&1)out|=1<<s;
 return out;
}
// Bank reading automaton for (11b)*101 followed by arbitrary digits.
const BD=[[4,1],[2,3],[4,5],[0,0],[4,4],[5,5]];
const CUT=[[4,1],[2,3],[3,2],[0,0],[5,5],[5,5]];
function guardedCandidate(requirePenultimate,requireEnd101=false){
 const near=["0101",requireEnd101===5?rev("101011101011101"):"1110101"];
 const suffixes=[...new Set(near.flatMap(s=>Array.from({length:s.length+1},(_,i)=>s.slice(0,i))))].sort((a,b)=>b.length-a.length);
 const rstart=["O"], observe=requireEnd101===6?CUT:BD;
 function parser(S,b){
  const next=[];
  for(const s of S){
   if(s==="O"){next.push("O");if(b==="0")next.push("V00");}
   else if(s[0]==="V"){
    const n=Number(s[1]),d=Number(s[2]);
    if(n!==1||!requirePenultimate||b==="0")
     next.push("S"+Math.min(n+1,2)+(n===0||requireEnd101<3?d:observe[d][1-Number(b)]));
   }else if(b==="1")next.push("V"+s.slice(1));
  }
  return [...new Set(next)].sort();
 }
 function step(s,b){
  const [m,u,G,E]=s;
  if(m==="R"){
   if(b==="#"){
    const ok=requireEnd101>=2?E>=0&&(E&1)!==0:E===3;
    const G2=G.filter(w=>w.startsWith("V2"));
    if(!ok||!u.endsWith(near[0])||G2.length===0)return ["X"];
    const seam=requireEnd101===6
     ? G2.some(w=>![1,5].includes(observe[Number(w[2])][1]))
     : u===near[1]&&(requireEnd101<3||G2.some(w=>observe[Number(w[2])][1]===5));
    return ["H",seam];
   }
   const ending=requireEnd101>=2?back9(E,b):E===3?3:E===0?Number(b):b==="101"[E]?E+1:-1;
   if(ending===-1||requireEnd101>=2&&ending===0)return ["X"];
   return ["R",suffixes.find(k=>(u+b).endsWith(k)),parser(G,b),ending];
  }
  if(m==="H")return b==="0"?["L",u]:["X"];
  if(b==="#")return ["X"];
  if(requireEnd101>=4&&["L","A","B"].includes(m)){
   if(m==="L"&&b==="1"&&!u||m==="B"&&b==="1")return ["X"];
   const w=(m==="L"?"":u)+b, p=["0101","010","01","0",""].find(p=>w.endsWith(p));
   const last=b==="1"?p==="0101"?2:1:m==="L"?0:G;
   return [m==="A"||m==="L"&&b==="1"?"B":"A",p,last];
  }
  if(m==="L")return b==="0"?["A"]:u?["B"]:["X"];
  if(m==="A")return ["B"];
  if(m==="B")return b==="0"?["A"]:["X"];
  return ["X"];
 }
 const states=[],t=[],a=[],ids=new Map();
 function intern(s){
  const key=JSON.stringify(s);
  if(!ids.has(key)){ids.set(key,states.length);states.push(s);}
  return ids.get(key);
 }
 intern(["R","0",parser(parser(rstart,"0"),"0"),requireEnd101>=2?-2:requireEnd101?0:3]);
 for(let j=0;j<states.length;j++){
  const s=states[j];a.push(s[0]==="L"||["A","B"].includes(s[0])&&(requireEnd101<4||s[2]!==1));
  t.push(ALPH.map(b=>intern(step(s,b))));
 }
 return minimize({t,a});
}
// Descending safety within a hypothesized regular family. Unlike the
// unrestricted bad-layer construction, this can stabilize even when
// there are infinitely many strict backward layers outside the family.
function maximumSafe(cap,penultimate=true,limit=15,ending=false){
 const C=guardedCandidate(penultimate,ending),blank=encode("0","","101");
 let d=C;
 for(let k=1;k<=limit;k++){
  let b,next;
  try{
   b=specialize({t:d.t,a:d.a.map(x=>!x)},cap,C);
   next=minimize(b);
  }catch(e){if(!e.message.endsWith(" cap"))throw e;console.log(JSON.stringify({retained:{k,cap,capped:e.message}}));return;}
  const lost=commonWord(d,{t:next.t,a:next.a.map(x=>!x)}), keepsBlank=accept(next,blank);
  auditPadding(next);
  // A concrete trace for the shortest excluded word: it stays within
  // C for at least k-1 episodes then either halts or leaves at k.
  if(lost!==null){
   let u=decoder(lost);
   for(let j=0;j<k;j++){
    A(!u.hit&&accept(C,encode(u.x,u.L,u.R)));
    u=step(u);
   }
   A(u.hit||!accept(C,encode(u.x,u.L,u.R)));
  }
  console.log(JSON.stringify({retained:{k,dfa:next.t.length,product:b.product,det:b.t.length,keepsBlank,lost,closed:lost===null}}));
  if(!keepsBlank||lost===null)return;
  d=next;
 }
}
function audit(){
 let n=0,halts=0;
 for(const x of ["0","1"])for(let l=0;l<128;l++)for(let r=0;r<128;r++){
  const L=l.toString(2).padStart(7,"0"), R="101"+r.toString(2).padStart(7,"0");
  const p=step({x,L,R}),v=run(encode(x,L,R));
  A.equal(v===null,p.hit);
  if(v!==null)A.deepEqual(decoder(v),{x:p.x,L:p.L,R:p.R});
  else halts++;
  n++;
 }
 console.log(JSON.stringify({fused,transducerAudit:{n,halts}}));
 if(fused){
  for(const penultimate of [false,true]){
   const c=guardedCandidate(penultimate);auditPadding(c);
   const z=closureWitness(c);
   A.equal(z.closed,undefined); A(z.output!==null);
   A(accept(c,z.word)); A(!accept(c,z.output));
   const u=step(z.input); A.deepEqual(decoder(z.output),{x:u.x,L:u.L,R:u.R});
   const c0=tape(z.input.x,z.input.L,z.input.R);
   for(let j=0;j<u.clock;j++)A(transition(c0));
   A.deepEqual(sides(c0),decoder(z.output));
   console.log(JSON.stringify({regularClosure:{penultimate,states:c.t.length,steps:u.clock,...z}}));
  }
 }
 let d={t:[[0,0,0]],a:[false]};
 const cap=Number(process.argv[2]??1000000);
 const candidates=fused?[guardedCandidate(false),guardedCandidate(true),guardedCandidate(true,true)]:[];
 for(let k=1;k<=25;k++){
  let raw;
  try {raw=specialize(d,cap);} catch(e){if(e.message!=="determinization cap")throw e;console.log(JSON.stringify({k,cap,capped:true}));break;}
  let m=minimize(raw);
  const paddingStates=auditPadding(m);
  const witness=separate(d,m);
  let sample=null;
  if(witness!==null){
   const z=decoder(witness);
   A.equal(direct(z.x,z.L,z.R,k-1),false);
   A.equal(direct(z.x,z.L,z.R,k),true);
   sample={...z,...rawStop(z,k)};
  }
  // Padding equivalence and exact independent checks on the full tape.
  for(const x of ["0","1"])for(let l=0;l<64;l++)for(let r=0;r<64;r++){
   const L=trim(l.toString(2).padStart(6,"0")), R=trim("101"+r.toString(2).padStart(6,"0"));
   const w=encode(x,L,R), w2="000"+w+"0000";
   const h=direct(x,L,R,k);
   A.equal(accept(m,w),h); A.equal(accept(m,w2),h);
  }
  if(k<=5)for(let i=0;i<candidates.length;i++){
   const w=commonWord(candidates[i],m);
   const p=w===null?null:decoder(w);
   console.log(JSON.stringify({candidateBad:{penultimate:i>0,end101:i===2,k,w,prepared:p&&{...p,...rawStop(p,k)}}}));
  }
  const blank=accept(m,encode("0","","101"));
  console.log(JSON.stringify({k,product:raw.product,det:raw.t.length,dfa:m.t.length,paddingStates,blank,sample}));
  if(blank||witness===null)break;
  d=m;
 }
}
if(require.main===module){
 if(process.argv[2]==="--prune"){
  maximumSafe(Number(process.argv[3]??180000),process.argv[4]!=="loose",15,process.argv[4]==="erasure"?6:process.argv[4]==="seamdeep"?5:process.argv[4]==="leftend"?4:process.argv[4]==="right9"?2:process.argv[4]==="seam101"?3:process.argv[4]==="end101");
 }else if(process.argv[2]==="--candidate"){
  const d=JSON.parse(require("node:fs").readFileSync(process.argv[3],"utf8"));
  console.log(JSON.stringify(closureWitness(d,Number(process.argv[4]??120000))));
 }else audit();
}
module.exports={run,encode,decoder,specialize,minimize,accept,closureWitness,guardedCandidate,right9,commonWord,advance,finish,init,ALPH};

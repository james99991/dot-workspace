// Independent executable transcription of F368's published four-call grammar.
// Exact primitive table is used separately; finite checks do not decide AA's orbit.
"use strict";
const assert = require("node:assert/strict");
const Tok={U:"010101",V:"010001",B:"01010001",C:"01011",b:"0001"};
const physical=w=>[...w].map(t=>Tok[t]).join("")+"0101";
const cache=new Map();
const put=(p,t)=>t===null?null:p+t;
function addFour(s){
  const n=s.match(/^U*/)[0].length, t=s[n], rest=s.slice(n+1);
  assert(["V","B","b"].includes(t),"add-four needs a b-leading word");
  return "U".repeat(n+(t==="B"?2:1))+({V:"B",B:"b",b:"V"})[t]+rest;
}
function evalSuffix(phase,word){
  if(word===null) return null;
  const key=phase+word;
  if(cache.has(key)) return cache.get(key);
  let i=0, p=phase, out="";
  while(i<word.length&&(word[i]==="U"||word[i]==="V")){
    const t=word[i++];
    if(p==="D") {
      if(t==="U") out+="V"; else p="P";
    } else if(p==="P") {
      if(t==="U") out+="U"; else {out+="UV";p="D";}
    } else out+="V";
  }
  const token=word[i]??"Z", tail=word.slice(i+1);
  let end;
  if(p==="D"){
    if(token==="Z") end="V";
    else if(token==="B") end=put("V",evalSuffix("E",tail));
    else if(token==="C") end="U"+tail;
    else end="C"+tail;
  } else if(p==="P"){
    if(token==="Z") end="UB";
    else if(token==="B") end=put("UB",evalSuffix("D",tail));
    else if(token==="b") end=put("Ub",evalSuffix("D",tail));
    else {
      const via=evalSuffix("D",evalSuffix("E",tail));
      end=via===null?null:addFour(via);
    }
  } else if(p==="E"){
    if(token==="Z") end="V";
    else if(token==="B") end="VC"+tail;
    else end=evalSuffix(token==="C"?"M":"P",tail);
  } else {
    if(token==="Z") end="VVC";
    else if(token==="C") end=null;
    else end=put("V",evalSuffix("E",evalSuffix(token==="B"?"P":"E",tail)));
  }
  const value=put(out,end);
  cache.set(key,value);
  return value;
}
function norm(p,s){
  const val=evalSuffix(p?"P":"D",s);
  if(val===null) return null;
  const lead=val.match(/^[UV]*/)[0];
  return {lead,suffix:val.slice(lead.length)};
}
function parity(n){
  let odd=false;
  for(;n;n&=n-1n) odd=!odd;
  return odd;
}
const code=w=>[...w].reduce((x,t)=>(x<<1n)^BigInt(t==="V"),0n);
function divX(n){
  // Prefix-XOR division by 1+z. All call sites supply zero parity.
  assert(!parity(n),"nonexact division by X");
  let y=n>>1n;
  const width=BigInt(n.toString(2).length);
  for(let i=1n;i<width;i<<=1n) y^=y>>i;
  return y;
}
function polyStep(P,suffix){
  const pending=!parity(P);
  const a=norm(pending,suffix);
  if(!a) return null;
  const n=BigInt(a.lead.length);
  return {P:(divX(pending?P:(P<<1n)^1n)<<n)^code(a.lead),
    suffix:a.suffix,pending,shift:n+BigInt(!pending)};
}
const table="1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD".replaceAll("_","").match(/.{3}/g);
const word=P=>P.toString(2).slice(1).replaceAll("0","U").replaceAll("1","V");
function prepare(P,suffix){
  const bits=physical(word(P)+suffix), ones=new Set();
  for(let i=0;i<bits.length;i++) if(bits[i]==="1") ones.add(-1-i);
  return {ones,head:0,q:0,ticks:0};
}
function transition(s){
  const x=table[2*s.q+Number(s.ones.has(s.head))];
  if(x==="---") return false;
  if(x[0]==="1") s.ones.add(s.head); else s.ones.delete(s.head);
  s.head+=x[1]==="R"?1:-1;
  s.q=x.charCodeAt(2)-65;
  s.ticks++;
  return true;
}
function atTape(s,P,suffix){
  if(s.q!==0||s.ones.size===0) return false;
  const bits=physical(word(P)+suffix);
  let pop=0;
  for(let i=0;i<bits.length;i++) if(bits[i]==="1"){if(!s.ones.has(s.head-1-i)) return false;pop++;}
  return pop===s.ones.size;
}

function clockedD(w){
  // Separate weighted recursion on the complete, non-normalized input.
  // Restored prefixes are charged only after the nested call returns.
  function go(p,w,k=0){
    const t=w[0]??"Z", tail=w.slice(1);
    const ok=(word,ticks)=>({word,ticks});
    const call=(base,prefix,q,word,carry=0)=>{
      const r=go(q,word,carry);
      if(r.word===null) return ok(null,base+r.ticks);
      const restore=[...prefix].reduce((n,t)=>n+Tok[t].length,0);
      return ok(prefix+r.word,base+r.ticks+restore);
    };
    if(p==="D"){
      if(t==="U") return call(8,"V","D",tail);
      if(t==="V") return call(0,"","P",tail);
      if(t==="B") return call(10,"V","E",tail);
      if(t==="C") return ok("U"+tail,19);
      if(t==="b") return ok("C"+tail,7);
      return ok("V",23);
    }
    if(p==="E"){
      if(t==="U"||t==="V") return call(t==="U"?8:10,"V","E",tail);
      if(t==="B") return ok("VC"+tail,21);
      if(t==="C") return call(8,"","M",tail);
      if(t==="b") return call(0,"","P",tail);
      return ok("V",21);
    }
    if(p==="P"){
      if(t==="U") return call(36,"U","P",tail);
      if(t==="V") return call(44,"UV","D",tail);
      if(t==="B") return call(56,"UB","D",tail);
      if(t==="b") return call(32,"Ub","D",tail);
      if(t==="Z") return ok("UB",79);
      const a=go("E",tail);
      if(a.word===null) return ok(null,39+a.ticks);
      const b=go("D",a.word);
      const ticks=41+a.ticks+b.ticks;
      return b.word===null?ok(null,ticks):ok(addFour(b.word),ticks+8);
    }
    if(t==="U") return call(8,"","M",tail,k+1);
    if(t==="V") return call(24+16*k,"V".repeat(k+1),"M",tail);
    if(t==="C") return ok(null,9);
    if(t==="Z") return ok("V".repeat(k+2)+"C",73+22*k);
    const a=go(t==="B"?"P":"E",tail);
    const pre=(t==="B"?5:7)+a.ticks;
    if(a.word===null) return ok(null,pre);
    const b=call(4+16*k,"V".repeat(k+1),"E",a.word);
    return ok(b.word,pre+b.ticks);
  }
  return go("D",w);
}

function literalBlank(sections=300){
  const t={ones:new Set(),head:0,q:0,ticks:0};
  for(let i=0;i<11;i++) assert(transition(t),"literal stopped on blank entry");
  assert(atTape(t,1n,""),"wrong exact 11-step seed");
  let P=1n,s="",maxPending=0,streak=0;
  for(let i=0;i<sections;i++){
    const a=polyStep(P,s);
    assert(a,"grammar stopped during finite blank replay");

    const clock=clockedD(word(P)+s);
    assert.equal(clock.word,word(a.P)+a.suffix,"weighted whole-word output mismatch");
    for(let j=0;j<4+clock.ticks;j++) assert(transition(t),"literal stopped during finite blank replay");
    assert(atTape(t,a.P,a.suffix),"literal tape differs at the exact weighted boundary");
    P=a.P;s=a.suffix;
    streak=a.pending?streak+1:0;
    maxPending=Math.max(maxPending,streak);
  }
  return {sections,ordinaryTicks:t.ticks,degree:P.toString(2).length-1,suffix:s,maxPending};
}
function closure(cap=302){
  const roster=[""];
  const seen=new Set(roster);
  let edges=0,pendingEdges=0,maxCleanLength=0,firsts={};
  for(let i=0;i<roster.length;i++){
    const root=roster[i];
    maxCleanLength=Math.max(maxCleanLength,root.length);
    let s=root;
    for(let k=0;k<=cap;k++){
      const a=norm(false,s);
      assert(a,"failed clean inside cap");
      if(!seen.has(a.suffix)){seen.add(a.suffix);roster.push(a.suffix);}
      edges++;
      if(k<cap){
        const p=norm(true,s);
        assert(p&&/^U+$/.test(p.lead),"pending must succeed and write a nonempty zero block");
        if(k===0) firsts[p.lead.length]=(firsts[p.lead.length]??0)+1;
        s=p.suffix;pendingEdges++;
      }
    }
  }
  return {roster,edges,pendingEdges,maxCleanLength,firsts};
}

function preparedCylinder(path) {
  let P0=0n,P=0n,Xi=1n,j=0n,s="";
  for(let i=0;i<path.length;i++){
    const need=path[i]==="1";
    if((!parity(P))!==need){P0^=Xi;P^=1n<<j;}
    const r=polyStep(P,s);
    assert.equal(r===null,i===path.length-1);
    if(!r) break;
    P=r.P;s=r.suffix;j+=r.shift;Xi^=Xi<<1n;
  }
  return P0;
}

function preparedFatalLiteral(path,limit=50000000) {
  const P=preparedCylinder(path);
  const t=prepare(P,"");
  let current=P,s="";
  for(let i=0;i<path.length;i++){
    assert.equal(!parity(current),path[i]==="1","constructed seed chose a different phase");
    const a=polyStep(current,s);
    assert.equal(a===null,i===path.length-1,"constructed seed chose a different halt index");
    const clock=clockedD(word(current)+s);
    const ordinary=4+clock.ticks-Number(a===null);
    assert(t.ticks+ordinary<=limit,"did not see a literal stop within prepared replay budget");
    for(let j=0;j<ordinary;j++) assert(transition(t),"prepared literal stopped before the predicted boundary");
    if(a){
      assert.equal(clock.word,word(a.P)+a.suffix,"weighted prepared output mismatch");
      assert(atTape(t,a.P,a.suffix),"prepared literal boundary mismatch");
      current=a.P;s=a.suffix;
    } else {
      assert.equal(clock.word,null);
      assert(!transition(t)&&t.q===3&&t.ones.has(t.head),"unexpected literal terminal query");
    }
  }
  return {degree:P.toString(2).length-1,ordinaryTicks:t.ticks,head:t.head};
}

function replayPreparedPrefix(P,sections) {
  const t=prepare(P,"");
  let s="";
  for(let i=0;i<sections;i++) {
    const a=polyStep(P,s);
    assert(a,"prepared prefix did not complete");
    const clock=clockedD(word(P)+s);
    assert.equal(clock.word,word(a.P)+a.suffix);
    for(let j=0;j<4+clock.ticks;j++) assert(transition(t),"prepared literal prefix stopped early");
    assert(atTape(t,a.P,a.suffix));
    P=a.P;s=a.suffix;
  }
  return {ordinaryTicks:t.ticks,degree:P.toString(2).length-1,suffix:s};
}

if(require.main===module){
  const count=Number(process.argv[2]??300);
  assert(Number.isSafeInteger(count)&&count>0);
  console.log("F368 exact blank-tape boundary replay",literalBlank(count));
  const stats=closure();
  assert.equal(stats.roster.length,457);
  assert.equal(stats.edges,138471);
  assert.equal(stats.pendingEdges,138014);
  assert.deepEqual(stats.firsts,{1:40,2:416,3:1});
  const digest=require("node:crypto").createHash("sha256")
    .update(JSON.stringify(stats.roster.slice().sort())).digest("hex");
  assert.equal(digest,"05e879763d27e9dcca7d2d337830da6b18b28938cceeab2743b562376a976cc5");
  console.log("F368 exact cap302 graph", {cleanStates:stats.roster.length,
    edges:stats.edges,pendingEdges:stats.pendingEdges,maxCleanLength:stats.maxCleanLength,
    firstPendingLengths:stats.firsts,digest});
  let s="";
  const path="1110"+"1".repeat(222)+"0"+"1".repeat(303)+"0";
  for(let i=0;i<path.length;i++){
    const a=norm(path[i]==="1",s);
    assert.equal(a===null,i===path.length-1);
    if(a) s=a.suffix;
  }
  const prepared=preparedFatalLiteral(path);
  assert.deepEqual(prepared,{degree:530,ordinaryTicks:14978808,head:-5656});
  console.log("Prepared sharp-cap fatal itinerary:",path.length,"phase queries; not a blank hit",prepared);
}
module.exports={polyStep,norm,literalBlank,closure,prepare,transition,atTape,physical,parity,preparedCylinder,replayPreparedPrefix};

"use strict";
const A=require("node:assert/strict");
const longBB=process.argv[3]==="fork-bblong";
const debtTerminal=process.argv[3]==="debt-terminal";
const forkBB=process.argv[3]==="fork-bb";
const forkAA=longBB||debtTerminal||forkBB||process.argv[3]==="fork-aa";
const ns=longBB?"ForkBBLongCertificate":debtTerminal?"BBDebtTerminalCertificate":forkBB?"ForkBBTerminalCertificate":forkAA?"ForkAATerminalCertificate":"AtomicDirectCertificate";
const dfa=forkAA?JSON.parse(require("node:fs").readFileSync(0,"utf8")):require("./h452-atomic-direct.json");
const tab="1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA".replaceAll("_","").match(/.{3}/g);
function work(d,b,w,rd,[p,q,h],a){
 const t=(q,a)=>d.t[q][a];
 if(p===0&&a<2)return rd?[0,h<0?q:t(q,h),a]:[0,t(q,a),-1];
 if(p===0)return [1,rd?t(t(t(q,2),Math.max(0,h)),w):t(t(q,w),2),-1];
 if(p===1&&a===b)return [rd?3:2,q,-1];
 if(p===2&&a<2)return [3,t(q,a),-1];
 if(p===3&&a<2)return [3,t(q,a),-1];
 return [4,0,-1];
}
function accept(d,[p,q]){
 return p===3?d.a[q]:p===2?d.a[d.t[q][0]]:false;
}
function guard(c,[p,z],a){
 if(!c)return [4,1];
 if(p===0&&a<2)return [0,(2*z+a)&255];
 if(p===0)return [1,Number(!(z&8)||(!(z&4)&&(!(z&128)||!!(z&32))))];
 if(p===1&&a<2)return [2,Number(a===0&&z===1)];
 if(p===2&&a<2)return [4,Number(!(a===1&&z===1))];
 if(p===4&&a<2)return [4,z];
 return [5,0];
}
function allowed([p,z]){return (p===2||p===4)&&(p===2||z===1);}
function actualGuard(src,g,a){
 if(!longBB||src!==0)return guard(src===2,g,a);
 const [p,x,t,z]=g;
 if(p===6){
  if(a<2)return [6,(2*x+a)&31,+(a===1&&(x===4||z===1)),+(a===0&&t===1)];
  return t?[7,4]:[8,1];
 }
 if(p===7&&a===0)return [8,1];
 if(p===7&&a===1)return x===1?[8,0]:[7,x-1];
 if(p===8&&a<2)return [8,x];
 return [9,0];
}
function actualAllowed(src,g){
 if(!longBB||src!==0)return allowed(g);
 return g[0]===7||(g[0]===8&&g[1]===1);
}
function build(i){
 const op=tab[i],src=i>>1,b=i&1,w=+op[0],rd=op[1]==="R",t=op.charCodeAt(2)-65,c=src===2;
 const ds=dfa[src],dt=dfa[t],sink=dt.t.findIndex((a,i)=>!dt.a[i]&&a.every(b=>b===i));
 let rows=[],seen=new Map(),skip=0;
 function id(W,G,q){
  const k=W+","+G+","+q;
  if(!seen.has(k)){seen.set(k,rows.length);rows.push({W,G,q,K:[]});}
  return seen.get(k);
 }
 id([0,0,-1],longBB&&src===0?[6,0,0,0]:c?[0,0]:[4,1],0);
 for(const r of rows){
  const {W,G,q}=r;
  // No dead-state shortcuts in the kernel certificate.
  A(!accept(dt,W)||!actualAllowed(src,G)||ds.a[q],JSON.stringify({i,W,G,q}));
  r.K=[0,1,2].map(a=>id(work(dt,b,w,rd,W,a),actualGuard(src,G,a),ds.t[q][a]));
 }
 return {rows,skip,i,src,t,b,w,rd,c,sink};
}
const reports=tab.flatMap((op,i)=>op==="---"?[]:[build(i)]);
console.error(JSON.stringify(reports.map(p=>({i:p.i,rows:p.rows.length,skip:p.skip}))));
if(process.argv[2]!=="lean")process.exit();
const list=(x,f=String)=>"["+x.map(f).join(",")+"]",array=(x,f)=>"#"+list(x,f);
const sym=j=>j===2?".mark":".bit "+!!j;
const bools=(z)=>Array.from({length:8},(_,i)=>Boolean((z>>i)&1));
function renderWork([i,q,b]){
 if(i===4)return ".reject";
 if(i===0)return ".before "+q+" "+(b<0?"none":"(some "+!!b+")");
 return [,".expected ",".needLeft ",".copy "][i]+q;
}
function renderGuard([i,z]){
 if(i===0)return ".before "+list(bools(z));
 if(i===5)return ".reject";
 return [,".head ",".left ",,".done "][i]+!!z;
}
function shards(xs){return Array.from({length:Math.ceil(xs.length/32)},(_,i)=>xs.slice(i*32,i*32+32));}
function blocks(name,xs,render,type){
 const parts=shards(xs);
 parts.forEach((v,i)=>console.log("private def "+name+i+" : Array "+type+" := "+array(v,render)));
 return array(parts.map((_,i)=>name+i));
}
function slot(g){
 if(!longBB)return renderGuard(g);
 const [p,x,t,z]=g;
 if(p===6)return ".before ⟨"+!!t+","+!!z+","+list(bools(x).slice(0,5))+"⟩";
 if(p===7)return ".left "+x;
 if(p===8)return ".done "+!!x;
 if(p===9)return ".reject";
 return ".old ("+renderGuard(g)+")";
}
function row(x){return "⟨"+renderWork(x.W)+","+slot(x.G)+","+x.q+","+array(x.K)+"⟩";}
function close(states,d,alpha){
 const p=[...new Set(states)];
 for(const q of p)for(const a of alpha){let u=d.t[q][a];if(!p.includes(u))p.push(u);}
 return p;
}
console.log((longBB?"import H452ForkRailGuard\nimport H452GuardedProduct":"import H452EscapeGuard")+"\nnamespace BB6.H452."+ns+"\nopen BB6.H452.Backward\nopen BB6.H452.GatePreimage\nopen "+(longBB?"BB6.H452.LadderSupport (mergeChecks)\nopen BB6.H452.GuardedProduct":"BB6.H452.LadderSupport")+"\nset_option maxHeartbeats 6000000\nset_option maxRecDepth 8192");
console.log(`def cell {T : Type} (x : Array (Array T)) (q : Nat) (d : T) : T :=
   ((x[q/32]?.getD #[])[q%32]?).getD d
def mkReader (tr : Array (Array (Array Nat))) (ok : Array (Array Bool)) : Reader Nat :=
  ⟨0,fun q a => (cell tr q #[])[(match a with | .bit false => 0 | .bit true => 1 | .mark => 2)]?.getD 0,
    fun q => cell ok q false⟩`);
for(const [i,d] of dfa.entries()){
 const t=blocks("dataD"+i+"_",d.t,r=>array(r),"(Array Nat)");
 const a=blocks("dataA"+i+"_",d.a,String,"Bool");
 console.log("def d"+i+" : Reader Nat := mkReader "+t+" "+a);
}
console.log("def bad : Mode → Reader Nat\n"+dfa.map((_,i)=>"  | ."+"ABCDEF"[i]+" => d"+i).join("\n"));
const tables=[];
for(const [i,d] of dfa.entries()){
 const before=close([0],d,[0,1]),after=close(before.flatMap(q=>[0,1].map(a=>d.t[d.t[q][2]][a])),d,[0,1]);
 A(after.every(q=>d.a[q]===d.a[d.t[q][0]]));A.equal(d.t[0][0],0);
 tables.push({before,after});
}
for(const field of ["before","after"]){
 console.log("def "+field+"States : Mode → List Nat\n"+tables.map((x,i)=>"  | ."+"ABCDEF"[i]+" => "+list(x[field])).join("\n"));
}
for(const r of reports){
 const {i,src,t,b,w,rd,c,rows}=r;
 const g=longBB?"(BB6.H452.ForkRailGuard.guard ."+"ABCDEF"[src]+")":"(BB6.H452.EscapeGuard.clamp "+c+")";
 const tp=longBB?" BB6.H452.ForkRailGuard.State":"";
 const args="(preReader d"+t+" "+!!b+" "+!!w+" "+rd+") "+g+" d"+src;
 const rr=blocks("dataRows"+i+"_",rows,row,"(ProductRow"+tp+")");
 console.log("private def rows"+i+" : ProductRows"+tp+" := ⟨"+rows.length+","+rr+"⟩");
 const chunks=[];
 for(let j=0;j<rows.length;j+=32){
  let n=Math.min(32,rows.length-j);
  const name="chunk"+i+"_"+j;
  chunks.push({name,j,n});
  console.log("private theorem "+name+" : (List.range' "+j+" "+n+").all (productRow "+args+" rows"+i+")=true := by decide");
 }
 function join(l,r){
  if(l+1===r)return chunks[l];
  const m=(l+r)>>1,a=join(l,m),b=join(m,r),name="join"+i+"_"+l+"_"+r;
  console.log("private theorem "+name+" : (List.range' "+a.j+" "+(a.n+b.n)+").all (productRow "+args+" rows"+i+")=true := mergeChecks (p := productRow "+args+" rows"+i+") (s := "+a.j+") (m := "+a.n+") (n := "+b.n+") "+a.name+" "+b.name);
  return {name,j:a.j,n:a.n+b.n};
 }
 const total=join(0,chunks.length);
 console.log(`theorem rule${i} (x : Word)
    (H : accepts (preReader d${t} ${!!b} ${!!w} ${rd}) x=true)
    (G : accepts ${g} x=true) : accepts d${src} x=true :=
  productSound ${args} rows${i} (by rw [List.range_eq_range']; exact ${total.name})
    ⟨${row(rows[0])},rfl,rfl,rfl,rfl⟩ x H G`);
}


const d=dfa[debtTerminal?0:2],read=(q,w)=>w.reduce((q,a)=>d.t[q][a],q);
if(forkAA){
const mode=debtTerminal?0:2;
const right=debtTerminal?[...("1100000100100")].reverse().map(Number):[0,0,1,0,0,1,0,1];
const pump=debtTerminal?[1]:[0,1,0,1];
const seed=[...new Set(tables[mode].before.map(z=>read(z,right)))];
const cycle=close(seed,d,[]);for(const q of cycle){const v=read(q,pump);if(!cycle.includes(v))cycle.push(v);}
const words=longBB ? ["00101101101101110010","001011011011011100111","00101101101101101110010","001011011011011011100111"] : debtTerminal?["110110010","1101100111","1101101110010","11011011100111"]:forkBB ? ["00101101110010","001011011100111","00101101101110010","001011011011100111"] : ["00110010","001100111"];
const end=close(cycle.flatMap(q=>words.map(l=>read(q,[2,...[...l].map(Number)]))),d,[0,1]);
A(end.every(q=>d.a[q]));
console.error(JSON.stringify({cycle,end,sizes:dfa.map(d=>d.t.length)}));
console.log("def cycle : List Nat := "+list(cycle));
console.log("def terminalStates : List Nat := "+list(end));
console.log("end BB6.H452."+ns);
process.exit();
}
const loop=[...new Set(tables[2].before.map(z=>read(z,[0,0,2,0,0,0])))];
for(const u of loop){const v=read(u,[1,1]);if(!loop.includes(v))loop.push(v);}
const end=close(loop.map(u=>read(u,[1,0])),d,[0,1]);
A(end.every(q=>d.a[q]));
console.log("def directLoop : List Nat := "+list(loop));
console.log("def directEnd : List Nat := "+list(end));
const emptyLoop=[...new Set(tables[2].before.flatMap(z=>["01100","011100"].map(stem=>
  read(z,[1,0,0,0,0,2,0,...[...stem].map(Number)]))))];
for(const u of emptyLoop){const v=read(u,[1,1]);if(!emptyLoop.includes(v))emptyLoop.push(v);}
const emptyEnd=close(emptyLoop.map(u=>read(u,[1,0])),d,[0,1]);
A(emptyEnd.every(q=>d.a[q]));
console.log("def emptyLoop : List Nat := "+list(emptyLoop));
console.log("def emptyEnd : List Nat := "+list(emptyEnd));
console.log("end BB6.H452.AtomicDirectCertificate");

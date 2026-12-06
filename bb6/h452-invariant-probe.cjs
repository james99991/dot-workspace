// Finite obstacle map; not a certificate. See H452.md.
const { step, start } = require("./h452-frontier.cjs");
const opts = Number(process.argv[2] ?? 200000);
if (!Number.isSafeInteger(opts) || opts < 1) throw Error("positive safe-integer limit required");
const tok = (l,i,t,k) => l[i]?.[0]===t && (k===undefined || l[i]?.[1]===k);
let s=start();
const tally={c:0,cLeftZero:0,cLeftO3:0,cW1OOdd:0,cRightNotO:0,eRightNotW:0,bLeftZ:0,bLeftO1RightLongO:0,aRightContainsZO:0,longZOLeft:0,longZORight:0,maxEStrips:0};
const first={}, leftOZO={};
function flag(key,i,yes){
  if(yes){tally[key]++;if(!Object.hasOwn(first,key)) first[key]={i,s};}
}
const anyZO=(x,long)=>x.some(([t,k],j)=>t==="Z"&&(!long||k>1)&&tok(x,j+1,"O"));
let E=0;
for(let i=0;i<opts;i++){
  const {q,l,r}=s;
  for(let j=0;j+2<l.length;j++) if(tok(l,j,"O")&&tok(l,j+1,"Z",1)&&tok(l,j+2,"O",1)){
    const k=[q,j===0?"top":"internal",l[j][1]].join("/");
    leftOZO[k]=(leftOZO[k]??0)+1;
  }
  flag("longZOLeft",i,anyZO(l,true));
  flag("longZORight",i,anyZO(r,true));
  if(q===0) flag("aRightContainsZO",i,anyZO(r,false));
  if(q===1) {
    flag("bLeftZ",i,tok(l,0,"Z"));
    flag("bLeftO1RightLongO",i,tok(l,0,"O",1)&&tok(r,0,"O")&&r[0][1]>1);
  }
  if(q===2){
    tally.c++;
    flag("cLeftZero",i,tok(l,0,"Z"));
    flag("cLeftO3",i,tok(l,0,"O",3));
    flag("cW1OOdd",i,tok(l,0,"W",1)&&tok(l,1,"O")&&l[1][1]%2===1);
    flag("cRightNotO",i,!tok(r,0,"O"));
  }
  if(q===4) {
    flag("eRightNotW",i,!tok(r,0,"W"));
    E++;
    tally.maxEStrips=Math.max(tally.maxEStrips,E-1);
  } else E=0;
  s=step(s);
  if(!s) throw Error("prepared halt from authentic macro index "+i);
}
console.log(JSON.stringify({opts,tally,first,leftOZO},null,2));

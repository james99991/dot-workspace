"use strict";
const A=require("node:assert/strict");
const {fullStep,outputs}=require("./f321-backward-reset.cjs");
const POW=(g)=>1n<<g;
function high(a,d,g){
 if(!g)return [a,d];
 const last=2n*(d+3n)*POW(g-1n);
 if(last>a+d+g+3n)return null;
 const D=last-3n;
 return [a+d+g-D,D];
}
function fars(a,d,t){
 while(t-- >0n){const q=fullStep(a,d);if(!q||q[2]!=="F")return null;[a,d]=q;}
 return [a,d];
}
function band(j,U){
 const Y=4n**j*U;
 return [2n*Y+2n-U-6n*j,4n*Y-3n-U-6n*j];
}
function direct(j,U){
 const [L,R]=band(j,U),out=[];
 const bits=BigInt(L.toString(2).length);
 for(const c of [1n,2n])for(let g=bits-5n;g<=bits+1n;g++){
  if(g<1n||g%2n!==(c===1n?1n:0n))continue;
  const X=(c+3n)*POW(g);
  if(X<L||X>R)continue;
  const p=U+X-c-g-5n;
  A.deepEqual(high(p,c,g),[U-2n,X-3n]);
  const v=fars(U-2n,X-3n,j);A(v);
  A.deepEqual(fullStep(...v),[4n**(j+1n)*U-2n,2n,"M"]);
  out.push({p,c,g,X});
 }
 return out;
}
function factor4(N){
 let k=0n;while(N%4n===0n){N/=4n;k++;}
 return [k,N];
}
function valuation2(N){let v=0;while(N%2n===0n){N/=2n;v++;}return v;}
function member(j,len){
 const [base,stride,den,lin,power]=len===7?[174n,384n,769n,2322n,5120n]:
  [20892n,32256n,64513n,304160n,327680n];
 const h=base+stride*j,P=POW(h),num=power*P-den*h-lin;
 A.equal(num%den,0n);
 const N=num/den, [k,U]=factor4(N);
 return {h,P,k,U,a:N-2n};
}
function requestedOneFar(j,g,c){
 const {h,P,U}=member(j,9), i=h-1n, v=POW(g);
 const num=4n*(c+3n)*POW(i)+3n*g+24n-3n*U, den=3n*v+1n;
 if(num%den||num<=0n)return null;
 const Y=num/den,X=v*Y,[L,R]=band(0n,U);
 if(X<L||X>R)return null;
 const p=U+X-c-i-g-11n, before=high(p,c,i);
 if(!before)return null;
 const q=fullStep(...before);if(q?.[2]!=="F")return null;
 const end=high(q[0],q[1],g);
 A.deepEqual(end,[U-2n,X-3n]);
 A.equal(3n*U+3n*X+Y,4n*(c+3n)*POW(i)+3n*g+24n);
 return {p,X,Y};
}
function authenticAudit(){
 let a=1n,d=1n,reset=0,phaseTwo=0,n=0, prior=null,word="";
 const rows={};
 while(reset<2048){
  const v=fullStep(a,d);A(v);
  if(v[2]==="E"||v[2]==="M"){
   reset++;
   if(v[1]===2n){
    phaseTwo++;
    const [k,U]=factor4(v[0]+2n),row=rows[k]??={checked:0,direct:0};
    row.checked++;
    const p=word.match(/^(H+)(F*)$/);
    if(prior&&p&&BigInt(p[2].length)===k-1n){
     const g=BigInt(p[1].length);
     A(direct(k-1n,U).some(q=>q.p===prior[0]&&q.c===prior[1]&&q.g===g));
     row.direct++;n++;
    }
   }
   prior=[v[0],v[1]];word="";
  }else if(prior)word+=v[2];
  [a,d]=v;
 }
 A.equal(phaseTwo,945);A.equal(n,679);
 return {reset,phaseTwo,direct:n,rows};
}
function audit(){
 let rejected7=0,rejected9=0;
 for(let j=0n;j<44n;j++)for(const r of [7,9]){
  const m=member(j,r), e=direct(m.k-1n,m.U);
  A.equal(e.length,1);
  const x=e[0];
  const n=r===7?1n:3n;
  const h1=high(m.a,2n,m.h);A(h1);
  const f=fars(...h1,n);A(f);
  const h2=high(...f,BigInt(r));A(h2);
  A.equal(fullStep(...h2),null);
  if(r===7){
   A.equal(m.k,3n);A.equal(x.c,2n);A.equal(x.g,m.h);
   A.equal(769n*(x.p+2n)+139778n+299910n*j,3925n*m.P);
   A.equal(valuation2(x.p+2n),1+valuation2(69889n+149955n*j));
   if(valuation2(x.p+2n)%2)rejected7++;
  }else{
   A.equal(m.k,1n);A.equal(x.c,1n);A.equal(x.g,m.h-1n);A.equal(x.p%64n,48n);
   A.equal(valuation2(x.p/2n),3);rejected9++;
  }
 }
 let c1g2=0,c2g3=0;
 for(let j=0n;j<44n;j++){
  const a=requestedOneFar(j,2n,1n);
  if(a){A.equal(a.p%24n,4n);A.equal(outputs(a.p,1n).length,0);c1g2++;}
  const b=requestedOneFar(j,3n,2n);
  if(b){A.equal(valuation2(b.p+2n),3);c2g3++;}
 }
 console.log(JSON.stringify({familiesChecked:88,rejected7,rejected9,c1g2,c2g3,authenticDiagnostic:authenticAudit()}));
}
function wide(){
 const q=requestedOneFar(4456n,12n,1n);A(q);
 A.equal(q.p%24n,6n);
 const parentShapes=outputs(q.p,1n).map(x=>[x.lastR,Number(x.a%8n),Number(x.d%6n)]);
 A.deepEqual(parentShapes,[["E",5,1],["M",6,1],["M",6,5]]);
 console.log(JSON.stringify({widePrepared:{j:4456,c:1,g:12,oldAnchorMod24:6,parentShapes}}));
}
if(require.main===module){audit();if(process.argv.includes("--wide"))wide();}
module.exports={high,band,direct,member,requestedOneFar};

'use strict';
// Exact prepared-counter classification for bounded (m,r), not blank reachability.
const mod = (x,n) => ((x%n)+n)%n;
const gcd = (x,y) => y===0n?x:gcd(y,x%y);
function inv(x,n) {
  let a=x,b=n,s=1n,t=0n;
  while (b) { const j=a/b; [a,b]=[b,a-j*b]; [s,t]=[t,s-j*t]; }
  if(a!==1n) throw Error('nonunit');
  return mod(s,n);
}
function residues(m,r,d) {
  const P=2n**r,Q=4n**m,D=2n*P*(Q-1n)+1n;
  const K=(2n*P-1n)*(d+3n),R=r-6n*m*(2n*P-1n),g=gcd(K,D);
  if(R%g) return null;
  const N=D/g; if(N===1n) return [0n,1n];
  const target=mod(inv(K/g,N)*(R/g),N);
  let u=1n,i=0n,hit=null;
  do { if(u===target) hit=i; u=2n*u%N; i++; } while(u!==1n);
  return hit===null?null:[hit,i];
}
function candidate(m,r,d,h) {
  const S=(d+3n)*(2n**h)+6n*m,P=2n**r,Q=4n**m;
  const D=2n*P*(Q-1n)+1n,V=(2n*P-1n)*S-r;
  if(V%D) return null;
  const B=V/D;
  // B = a+d+h+5-X; hence a = B+X-d-h-5.
  const A=B+S-6n*m-d-h-5n;
  const inImage=d===1n?A>=6n&&A%2n===0n:A>=10n&&A%4n===2n;
  return {a:A, valid: B>=2n&&(Q-1n)*B<=S-4n&&inImage};
}
function verify(a,d,h,m,r) {
  for(const [branch,n] of [['H',h],['F',m],['H',r]]) {
    for(let i=0n;i<n;i++) {
      if(branch==='H') {
        if(a<d+2n) return false;
        [a,d]=[a-d-2n,2n*d+3n];
      } else {
        if(d<3n*a+1n) return false;
        [a,d]=[4n*a+6n,d-3n*a];
      }
    }
  }
  return a===d+1n;
}
let divisibility=0,witnesses=0;
const progressions=[];
for(let m=1n;m<=4n;m++) for(let r=1n;r<=9n;r++) for(let d=1n;d<=2n;d++) {
  const C=residues(m,r,d); if(C===null) continue;
  divisibility++;
  const [offset,period]=C,w=d===1n?2n:4n;
  const stride=period*w/gcd(period,w);
  for(let i=0n;i<stride/period;i++) {
    let h=offset+i*period; while(h<2n) h+=stride;
    // h >= 2 fixes X and therefore B modulo 4 along this class.
    const S4=(6n*m)%w,P=2n**r,Q=4n**m,D=2n*P*(Q-1n)+1n;
    const B4=mod(inv(mod(D,w),w)*((2n*P-1n)*S4-r),w);
    if(mod(B4-d-h-5n,w)!==(d===1n?0n:2n)) continue;
    while(!candidate(m,r,d,h)?.valid) h+=stride;
    progressions.push([m,r,d,h,stride].map(String).join(','));
    for(let j=0n;j<8n;j++) {
      const k=h+j*stride,C=candidate(m,r,d,k);
      if(!C?.valid) throw Error('bad family');
      if(!verify(C.a,d,k,m,r)) throw Error('bad replay');
      witnesses++;
    }
  }
}
console.log({divisibility,witnesses,progressions});

if(process.argv.includes('--exhaustive')) {
  let total=0,halts=0;
  for(let m=1n;m<=4n;m++) for(let r=0n;r<=8n;r++) for(let d=0n;d<=4n;d++)
    for(let h=0n;h<=8n;h++) for(let a=0n;a<=500n;a++) {
      const X=(d+3n)*2n**h,S=X+6n*m,P=2n**r,Q=4n**m,B=a+d+h+5n-X;
      const expected=B>=2n&&(Q-1n)*B<=S-4n&&
        (2n*P*(Q-1n)+1n)*B+r===(2n*P-1n)*S;
      const actual=verify(a,d,h,m,r);
      if(actual!==expected) throw Error(`criterion mismatch: ${[a,d,h,m,r]}`);
      total++; if(actual) halts++;
    }
  console.log({total,halts});
}

/* Independent disk/half-plane comparator. No model, normalization, or publication change. */
const screen = (Nw=500,Nd=500,Nq=256)=>{
const pi=Math.PI,W=.3,S=Math.PI/6,K=Math.exp(-S*S),cap=.01,L=Math.sqrt(.9);
const T=[5*pi,7*pi],C=[0,pi/2];
const f0=(s)=>s===0?1:Math.sin(s)/s;
function pbound([l,h],du,dd){
  const Lu=2*W/pi*((h-l)+(W/8)*(h*h-l*l));
  const Ld=W/pi*(h*h-l*l)/2;
  const errQ=(W/(2*pi))*2*(h-l)**3/(24*Nq*Nq);
  return Lu*du+Ld*dd+errQ;
}
const scaleW=pi/4/Nw,scaleD=(1-W)/Nd;
const eC=pbound(C,scaleW/2,scaleD/2),eT=pbound(T,scaleW/2,scaleD/2);
const setup=([l,h])=>{const q=Array.from({length:Nq},(_,i)=>l+(i+.5)*(h-l)/Nq);return {q,m:(h-l)/(pi*Nq),cos:Array.from({length:Nd+1},(_,j)=>{const d=W/2+scaleD*j;return q.map(x=>Math.cos(d*x));})}};
const t=setup(T),c=setup(C);
const us=[[L,L],[L,1],[1,L],[1,1]];
const dot=(A,B)=>A[0]*B[0]+A[1]*B[1];
function project(target, planes){
 const nr=Math.hypot(...target);
 function okay(v){return dot(v,v)<=1+1e-10&&planes.every(([a,b])=>dot(a,v)<=b+1e-11)}
 let max=-Infinity,best=null;
 function test(v){if(okay(v)){let z=dot(target,v);if(z>max){max=z;best=v;}}}
 if(nr<=1e-17)test([0,0]);else test(target.map(t=>t/nr));
 for(let j=0;j<planes.length;j++){
  const [a,b]=planes[j],v=Math.hypot(...a);if(v<1e-15)continue;
  const v0=b/v;
  if(v0>=-1-1e-12&&v0<=1+1e-12){
   const w0=Math.sqrt(Math.max(0,1-v0*v0));
   for(const s of [-1,1])test([(a[0]*v0-a[1]*w0*s)/v,(a[1]*v0+a[0]*w0*s)/v]);
  }
  for(let k=0;k<j;k++){
   const [u,z]=planes[k],dt=a[0]*u[1]-a[1]*u[0];
   if(Math.abs(dt)>1e-16)test([(b*u[1]-a[1]*z)/dt,(a[0]*z-b*u[0])/dt]);
  }
 }
 return {max,best};
}
function prepared(D,w,v){
 const a=D.q.map(x=>f0(x*w/2)),b=D.q.map(x=>f0(x*v/2));let u=0,z=0;
 const vec=a.map((x,i)=>{u+=x*x;z+=b[i]*b[i];return x*b[i]*D.m*Math.sqrt(w*v)*K;});
 return {u:u*w*D.m,z:z*v*D.m,vec};
}
let candidate=null,universal=null,fixedCheck=null;
for(let j=0;j<=Nw;j++){
 const w=W*Math.sin(j*scaleW)**2,v=W-w,T0=prepared(t,w,v),C0=prepared(c,w,v);
 for(let k=0;k<=Nd;k++){
  let x=0,y=0;for(let i=0;i<Nq;i++){x+=T0.vec[i]*t.cos[k][i];y+=C0.vec[i]*c.cos[k][i];}
  const tt=[x,(T0.u-T0.z)/2],t0=(T0.u+T0.z)/2;
  const M=us.map(([g,h])=>[[g*h*y,(g*g*C0.u-h*h*C0.z)/2],(g*g*C0.u+h*h*C0.z)/2]);
  const P=M.map(([a,z])=>[a,cap+eC-z]);
  if(P.some(([a,z])=>z< -Math.hypot(...a)-1e-10))continue;
  const opt=project(tt,P);
  if(!opt.best)continue;
  const upper=.9*(t0+opt.max+eT);
  if(!universal||upper>universal.upper)universal={upper,w,d:W/2+k*scaleD,loc:opt.best};
  const cand=project(tt,M.map(([a,z])=>[a,cap-z]));
  if(cand.best&&(!candidate||.9*(t0+cand.max)>candidate.p)){
    const Y=cand.best[1],B=cand.best[0];const grad=[(T0.u*(1+Y)+Math.min(0,B*x)/L),(T0.z*(1-Y)+Math.min(0,B*x)/L)];
    candidate={p:.9*(t0+cand.max),w,d:W/2+k*scaleD,loc:cand.best,diagNonnegative:Math.min(...grad)>0,M};
  }
 }
}
return {Nw,Nd,Nq,eT,eC,candidate,universal};
};
const n = Number(process.argv[2]||500);
console.log(JSON.stringify(screen(n,n,256),null,2));

// Candidate search; use replay.py to independently check the selected examples.
const search=()=>{
 const eta=Math.exp(-((Math.PI/6)**2)),C=.01,L=Math.sqrt(.9),W=.3;
 const sinc=x=>Math.abs(x)<1e-15?1:Math.sin(x)/x;
 const range=(a,b,n)=>Array.from({length:n},(_,i)=>a+(i+.5)*(b-a)/n);
 const qT=range(5*Math.PI,7*Math.PI,192),qC=range(0,Math.PI/2,192);
 const grid=(w,v,qs,mul)=>{const g=qs.map(q=>sinc(q*w/2)),h=qs.map(q=>sinc(q*v/2));return [w/Math.PI*mul*g.reduce((s,a)=>s+a*a,0),v/Math.PI*mul*h.reduce((s,a)=>s+a*a,0),g.map((a,i)=>a*h[i]*Math.sqrt(w*v)/Math.PI*mul)]};
 function paircx(w,dd,n=192,qT0=qT,qC0=qC){let v=W-w,gt=grid(w,v,qT0,2*Math.PI/n),gc=grid(w,v,qC0,Math.PI/(2*n));
 const x=(G,qs)=>G.reduce((s,a,i)=>s+a*Math.cos(qs[i]*dd),0)*eta;
 return [gt[0],gt[1],x(gt[2],qT0),gc[0],gc[1],x(gc[2],qC0)];
 }
 const caps=[[L,L],[L,1],[1,L],[1,1]];
 function q2(A,B,X,t,u){return A*t*t+B*u*u+2*X*t*u;}
 function b2(A,B,X){
 let p=Math.min(...caps.map(([t,u])=>q2(A,B,X,t,u)));
 if(X<0){
  for(const t of [L,1]){let u=Math.max(L,Math.min(1,-X*t/B));p=Math.min(p,q2(A,B,X,t,u))}
  for(const u of [L,1]){let t=Math.max(L,Math.min(1,-X*u/A));p=Math.min(p,q2(A,B,X,t,u))}
 }
 return p;
 }
 function eval2(G,s2,locked,w){
 const [A,B,X,M,N,Z]=G;const s=locked?(W-w)/W:s2,u=Math.sqrt(s),v=Math.sqrt(1-s),z=Z*u*v;
 let c=-1, minRequired=Infinity;
 if(X>=0&&!locked){c=1;for(const [t,h] of caps){const base=M*s*t*t+N*(1-s)*h*h;c=Math.min(c,z===0?(base<=C?1:-Infinity):(C-base)/(2*z*t*h));}}
 if(c< -1-1e-12)return null;
 c=Math.max(-1,Math.min(1,c));
 const cn=Math.max(...caps.map(([t,h])=>q2(M*s,N*(1-s),z*c,t,h)));
 if(cn>C+1e-12)return null;
 return {center:cn,low:b2(A*s,B*(1-s),X*u*v*c),cosPhase:c,s};
 }
 let twin={locked:{low:0},relaxed:{low:0}};
 for(let i=1;i<=110;i++){
  let w=(W/2)*i/110, v=W-w;
  const gt=grid(w,v,qT,2*Math.PI/qT.length),gc=grid(w,v,qC,Math.PI/(2*qC.length));
  for(let j=0;j<=200;j++){
   let d=W/2+(1-W)*j/200;
   const x=(G,qs)=>G.reduce((s,a,i)=>s+a*Math.cos(qs[i]*d),0)*eta;
   const G=[gt[0],gt[1],x(gt[2],qT),gc[0],gc[1],x(gc[2],qC)];
   const t=eval2(G,0,true,w);if(t&&t.low>twin.locked.low)twin.locked={...t,w,d};
   for(let p=0;p<=150;p++){const t=eval2(G,p/150,false,w);if(t&&t.low>twin.relaxed.low)twin.relaxed={...t,w,d};}
  }
 }
 const step=.00025,ng=Math.ceil(1/step)+1,Gt=[],Gc=[];
 const T=grid(.075,.075,qT,2*Math.PI/qT.length),S=grid(.075,.075,qC,Math.PI/(2*qC.length));
 for(let i=0;i<ng;i++){let d=i*step;Gt.push(T[2].reduce((s,a,i)=>s+a*Math.cos(qT[i]*d),0));Gc.push(S[2].reduce((s,a,i)=>s+a*Math.cos(qC[i]*d),0));}
 function lint(G,d){let k=d/step,i=Math.floor(k);return G[i]+(G[i+1]-G[i])*(k-i);}
 const pts=Array.from({length:16},(_,k)=>Array.from({length:4},(_,j)=>(k>>j)&1?1:L));
 function quad(M,t){let o=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)o+=M[i][j]*t[i]*t[j];return o}
 function minP(M){
  const z=[L,L,L,L];
  for(let n=0;n<25;n++)for(let i=0;i<4;i++){
   let s=0;for(let j=0;j<4;j++)if(j!==i)s+=M[i][j]*z[j];
   if(M[i][i]>1e-15)z[i]=Math.max(L,Math.min(1,-s/M[i][i]));
  }
  const p=quad(M,z);let lower=p;
  for(let i=0;i<4;i++){let g=0;for(let j=0;j<4;j++)g+=2*M[i][j]*z[j];lower+=g*((g>=0?L:1)-z[i]);}
  return {low:lower,witness:p};
 }
 function eval4(a,b,theta,exact=false){
  let x=[-a,-b,b,a],u=Math.cos(theta)/Math.sqrt(2),v=Math.sin(theta)/Math.sqrt(2),amp=[u,-v,v,-u];
  let mt=[],mc=[];
  for(let i=0;i<4;i++){mt.push([]);mc.push([]);for(let j=0;j<4;j++){const d=Math.abs(x[i]-x[j]);let g,h;
   if(exact){const nn=4096, tt=range(5*Math.PI,7*Math.PI,nn),ss=range(0,Math.PI/2,nn);
    g=tt.reduce((s,q)=>s+sinc(q*.075/2)**2*Math.cos(d*q),0)*.15/nn;
    h=ss.reduce((s,q)=>s+sinc(q*.075/2)**2*Math.cos(d*q),0)*.0375/nn;
   }else{g=lint(Gt,d);h=lint(Gc,d);}
   const factor=amp[i]*amp[j]*(i===j?1:eta);mt[i].push(g*factor);mc[i].push(h*factor);
  }}
  const center=Math.max(...pts.map(t=>quad(mc,t)));
  if(center>C)return null;
  return {a,b,theta,center,...minP(mt)};
 }
 let b4={low:0};
 for(let i=0;i<=70;i++)for(let j=0;j<=50;j++){let a=.16+i*.004,b=.038+j*.0035;if(a-b<.075||a>.4625)continue;
 for(let k=0;k<=30;k++){const o=eval4(a,b,k*Math.PI/60);if(o&&o.low>b4.low)b4=o;}}
 const refine=(v,fun,scales)=>{for(const del of [1,.35,.12,.04,.012])for(let z=0;z<7;z++){let old=v;for(let a=-1;a<=1;a++)for(let b=-1;b<=1;b++)for(let c=-1;c<=1;c++){
 const n=fun(old,[a,b,c],scales,del);if(n&&n.low>v.low)v=n;
 }if(v===old)break;}return v;};
 b4=refine(b4,(v,d,k,s)=>{let a=v.a+d[0]*k[0]*s,b=v.b+d[1]*k[1]*s,t=v.theta+d[2]*k[2]*s;return a<.4625&&a-b>=.075&&b>=.0375&&t>=0&&t<=Math.PI/2?eval4(a,b,t):null},[.004,.004,.04]);
 const backup=eval4(.25,1/12,Math.PI/4,true);
 let safe4=eval4(b4.a+.0001,b4.b,b4.theta,true)??eval4(b4.a,b4.b,b4.theta,true)??backup;
 return {eta,C,L,twin,four:b4,safe4,baseline4:backup};
};
console.log(JSON.stringify(search(), null, 2));

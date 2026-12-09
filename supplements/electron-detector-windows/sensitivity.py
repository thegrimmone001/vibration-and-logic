import itertools,json,math
X=[-0.248372,-0.082788,0.082788,0.248372]
A=[math.cos(.8296780409572782)/math.sqrt(2),-math.sin(.8296780409572782)/math.sqrt(2),math.sin(.8296780409572782)/math.sqrt(2),-math.cos(.8296780409572782)/math.sqrt(2)]
W=[.075]*4
Q=math.pi/6
G=math.sqrt(.9)
CORNERS=list(itertools.product((G,1),repeat=4))
def band(lo,hi,length,shift=0,n=8192):
 h=(hi-lo)/n
 m=[[0.]*4 for _ in X]
 h2=(Q*Q)
 K=[[math.exp(-h2*(1-(math.exp(-.5*((x-y)/length)**2) if length else float(x==y)))) for y in X] for x in X]
 for j in range(n):
  q=lo+(j+.5)*h-shift
  s=[a*math.sqrt(w/(2*math.pi))*(math.sin(q*w/2)/(q*w/2) if abs(q)>1e-12 else 1.) for a,w in zip(A,W)]
  for i in range(4):
   for k in range(i+1):
    m[i][k]+=s[i]*s[k]*math.cos(q*(X[i]-X[k]))*K[i][k]
 for i in range(4):
  for k in range(i+1):m[i][k]*=h; m[k][i]=m[i][k]
 return m
def matpair(lo,hi,l,shift,n):
 u=band(lo,hi,l,shift,n);v=band(-hi,-lo,l,shift,n)
 return [[u[i][j]+v[i][j] for j in range(4)] for i in range(4)]
def power(m,a):return sum(z*a[i]*a[j] for i,row in enumerate(m) for j,z in enumerate(row))
def run(l,s=0,n=4096):
 target=matpair(5*math.pi,7*math.pi,l,s,n)
 central=matpair(0,math.pi/2,l,s,n)
 # target is coordinatewise monotone on the transmission box for these cases
 pos=min(min(row) for row in target)
 return {'corr_length':l,'tilt_over_pi':s/math.pi,'target_min_if_positive':power(target,[G]*4) if pos>0 else None,'min_target_matrix_entry':pos,'center_max':max(power(central,c) for c in CORNERS)}
rows=[run(l) for l in [0,.08,.15,.3,.6,1.2,1e6]]
tilts=[run(0,math.pi*t) for t in [0,.05,.10,.15,.20,.25,.5]]
with open('sensitivity-results.json','w') as f:json.dump({'spatial_phase_correlation':rows,'fixed_tilt':tilts},f,indent=2)
print(json.dumps({'spatial_phase_correlation':rows,'fixed_tilt':tilts},indent=2))

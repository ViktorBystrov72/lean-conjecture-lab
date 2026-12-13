"""Search for interval witnesses. Only the Lean checks certify the result."""
from fractions import Fraction as F
from math import floor,ceil
from pathlib import Path
from functools import lru_cache
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"follow-up/row-guards"))
import check as test

CAP = test.U
NANO = 10**9
S = 10**12


def quantize(a):
    return F(floor(a[0]*S),S),F(ceil(a[1]*S),S)


def enclosure(boxes):
    return test.span([pt for b in boxes for pt in test.corners(b)])


def load(boxes):
    result={}
    for line in boxes.read_text().splitlines():
        m,k,d,x,X,y,Y=map(int,line.split())
        result.setdefault(m,[]).append((k,k+1,d,x,X,y,Y))
    return result


def merged(rows, width):
    cur=[]
    for r in rows:
        if cur and (r[0]!=cur[-1][1] or len(cur)>=width):
            yield combine(cur)
            cur=[]
        cur.append(r)
    if cur:
        yield combine(cur)


def combine(span):
    k,end,d,x,X,y,Y=zip(*span)
    return k[0],end[-1],d[0],min(x),max(X),min(y),max(Y)


def transform(row,sym):
    k,e,d,x,X,y,Y=row
    box=((F(x,NANO),F(X,NANO)),(F(y,NANO),F(Y,NANO)))
    return test.transform((box,test.dir_at(k,d),test.dir_at(e,d)),sym)


def im(a):
    return '⟨%d,%d,%d⟩'%(floor(a[0]*S),ceil(a[1]*S),S)


def vm(a):
    return '⟨'+im(a[0])+','+im(a[1])+'⟩'


def bracket(strings):
    return '['+', '.join(strings)+']'


def both(a,b):
    return '⟨'+a+','+b+'⟩'


def midpoint(a,b):
    if a>=b:
        raise ValueError('no probe')
    n=floor((a+b)*S/2)
    if not a<F(n,S)<b:
        raise ValueError('probe interval too narrow')
    return n


def level(ws):
    if len(ws)==1:
        return -S
    return midpoint(max(z[2][1] for w in ws[:-1] for z in w),min(z[2][0] for z in ws[-1]))


def probe(ws):
    return max(z[0][0] for w in ws for z in w),min(z[0][1] for w in ws for z in w)


def single(ws,ratio):
    l,u=probe(ws)
    for _,tip,_,c,s in ws[-1]:
        if s[1]>0:
            u=min(u,tip[0][0]-s[1]/((1+c[0])*ratio[0]))
        if s[0]<0:
            l=max(l,tip[0][1]-c[0]*(1+s[0]/(1+c[0]))/ratio[1])
    return midpoint(l,u)


def double(v,h,p,ratio):
    ix=probe(v)
    iy=probe(h)
    x,y=p
    l=max(0,x[1]-ix[1],(y[1]-iy[1])/ratio[0])
    u=min(x[0]-ix[0],(y[0]-iy[0])/ratio[1])
    return midpoint(l,u)


def station(roles,raw,flips):
    v,h=roles
    if h:
        assert h[-1]==v[-1]
    rows={i:[test.transform(t,flips) for t in raw[i]] for i in v+h}
    vert=[test.wall_tiles(rows[i]) for i in v]
    horiz=[test.wall_tiles([test.transform(t,(1,0,0)) for t in rows[i]]) for i in h]
    p=tuple(quantize(c) for c in test.outer_tip(vert[-1]))

    def emit(ratio):
        if h:
            param=double(vert,horiz,p,ratio)
            lx=level(horiz)
        else:
            param=single(vert,ratio)
            lx=0
        return '⟨tile%d,%s,%s,%s,%d,%d,%d,%s⟩'%(v[-1],
            bracket('tile%d'%i for i in v[:-1]),bracket('tile%d'%i for i in h[:-1]),
            vm(p),lx,level(vert),param,str(bool(h)).lower())
    return p,emit


def wallsproof(roles):
    v,h=roles
    def chain(xs):
        r='trivial'
        for i in reversed(xs):
            r=both('covered%d'%i,r)
        return r
    return both('covered%d'%v[-1],chain(v[:-1])+','+chain(h[:-1]))


def center_profile(states,other,left):
    def accepts(box):
        for pos,u,v,_,_,_ in other:
            d=test.gap(box,pos) if left else test.gap(pos,box)
            if test.magnitude(test.interval_dot(v,d))>=1 or test.interval_dot(u,d)[0]<=-1:
                return False
        return True
    def cover(rows):
        box=enclosure([r[0] for r in rows])
        if accepts(box):
            return [box]
        if len(rows)==1:
            raise ValueError('reverse or transverse')
        h=len(rows)//2
        return cover(rows[:h])+cover(rows[h:])
    return cover(states)


def check_tilt(states,bounds,left):
    for pos,u,v,lat,t,T in states:
        s,B=bounds
        if left:
            lo,hi=(t-B)/(1+t*B),(T-s)/(1+T*s)
            z=test.neg(lat)
        else:
            lo,hi=(s-T)/(1+s*T),(B-t)/(1+B*t)
            z=lat
        if hi>0 and test.HALF+z[0]<hi or lo<0 and test.HALF-z[1]<-lo:
            raise ValueError('tilt')


def face_route(f,g,P,Q):
    a=test.native(f,P,True)
    b=test.native(g,Q,False)
    def limits(xs):
        return quantize((min(r[-2] for r in xs),max(r[-1] for r in xs)))
    A,B=limits(a),limits(b)
    check_tilt(a,B,True)
    check_tilt(b,A,False)
    xs=center_profile(a,b,False)
    ys=center_profile(b,a,True)
    profiles=[both(im(t),bracket(vm(z) for z in ps)) for t,ps in ((A,xs),(B,ys))]
    dirs=[test.ratio_box(r[1]) for r in a+b]
    return (min(x[0] for x in dirs),max(x[1] for x in dirs)),'.faces '+' '.join(profiles)


def witness(spec,slabs):
    sym,first,last,(f,g),mode=spec
    raw={j:[transform(r,sym) for r in row] for j,row in slabs.items()}
    turned=not last[1]
    P,a=station(first,raw,(0,0,0))
    T,b=station(last,raw,(int(turned),1,1))
    Q=tuple((CAP-c[1],CAP-c[0]) for c in (T[::-1] if turned else T))
    if mode=='chord':
        direction=test.gap(Q,P)
        if min(z[0] for z in direction)<=0:
            raise ValueError('chord cone')
        ratio=test.ratio_box(direction)
        route='.chord'
    else:
        ratio,route=face_route(raw[f],raw[g],P,Q)
    lo,hi=quantize(ratio)
    if lo<=0:
        raise ValueError('nonpositive slope')
    first_end=a((lo,hi))
    last_end=b((1/hi,1/lo) if turned else (lo,hi))
    if mode=='chord':
        for m in (f,g):
            test.chord(raw[m],P,Q)
    mirrors=bracket(m for m,k in zip(('.swap','.flipX','.flipY'),sym) if k)
    w='⟨%s,\n    %s,\n    %s,\n    %s,tile%d,tile%d,%d,%d,\n    %s⟩'%(mirrors,
       first_end,last_end,str(turned).lower(),f,g,int(lo*S),int(hi*S),route)
    proof='⟨%s,%s,covered%d,covered%d⟩'%(wallsproof(first),wallsproof(last),f,g)
    return w,proof


def typed(spec,data):
    _,a,b,(f,g),_=spec
    req=sorted(set(a[0]+a[1]+b[0]+b[1]+[f,g]))
    for width in [128,64,32,16,8,4,2,1]:
        slabs={m:list(merged(data[m],width)) for m in req}
        try:
            w,proof=witness(spec,slabs)
            return slabs,w,proof
        except (ValueError,ZeroDivisionError):
            if width==1:
                raise


def generate(spec,data):
    slabs,w,proof=typed(spec,data)
    defs=''
    for m,items in slabs.items():
        rows=',\n  '.join('⟨%s,%s,⟨%s,%s,%s,%s⟩⟩'%(l,h,x,X,y,Y) for l,h,d,x,X,y,Y in items)
        defs+='private def tile%d : Ticket := ⟨%d,%d,[\n  %s]⟩\n\n'%(m,m,items[0][2],rows)
    defs+='private def witness : Witness :=\n  '+w+'\n\n'
    defs+='private theorem checked : witness.span.check := by decide +kernel\n\n'
    return defs,proof,bracket(map(str,slabs))


def materialize(recipe,boxes,path):
    from leaf import end
    defs,proof,keys=generate(recipe[-1],load(boxes))
    i,k=recipe[:2]
    text=defs+f'#bound18 "{path}" {keys}\n\n'
    # Use the inferred input of the first enclosure before elaborating the tuple.
    spec=recipe[2]
    triples=recipe[8]
    cs=[]
    for m,op,n in zip(triples[::3],triples[1::3],triples[2::3]):
        code=['.x','.y','.angle'][op//2]
        cs.append('⟨%s %d %d%s,%s⟩'%(code,m,n,' 128' if op>=4 else '',str(op%2==0).lower()))
    text+=f'private def domain : Input := ⟨0x{spec},{bracket(cs)}⟩\n\n'
    text+=f'private theorem ready : witness.valid domain := {proof}\n\n'
    return text+end(i,k,'guarded ready checked')

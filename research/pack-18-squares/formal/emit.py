"""Emit replay input. All data in this file and search.cpp are untrusted."""
from pathlib import Path

def decode(path):
    def integers():
        with Path(path).open("rb") as f:
            for line in f:
                yield from map(int, line.split())
    data = integers()
    def take(n): return tuple(next(data) for _ in range(n))
    start,end,last,total=take(4)
    events=[]
    for k in range(total):
        src,n,targets=take(3)
        local,other=take(n),take(n)
        jobs=[]
        for _ in range(targets):
            mark,bands=take(2)
            edits=[]
            for _ in range(bands):
                band,size=take(2)
                commands=[]
                for _ in range(size):
                    op,arg,i,count,a,b,r=take(7)
                    code=op+(arg<<3)+(i<<10)+(count<<18)
                    if op in (4,5,6) and count:
                        assert abs(a)<=2**27 and abs(b)<=2**27 and abs(r)<=2**60
                        code+=((a+2**27)<<26)+((b+2**27)<<55)+((r+2**60)<<84)
                    commands.append(code)
                edits.append((band,commands))
            jobs.append((mark,edits))
        events.append((src,local,other,jobs))
    assert next(data,None) is None
    return start,end,last,events

def binary(source, out, mask, cuts=()):
    """A sequence of length-prefixed little-endian unsigned integers."""
    start,end,last,events=decode(source)
    buf=bytearray()
    def put(n):
        size=(n.bit_length()+7)//8
        buf.append(size)
        buf.extend(n.to_bytes(size,'little'))
    put(mask)
    put(len(cuts)//3)
    for x in cuts:put(int(x))
    put(start)
    put(last+1)
    put(len(events))
    for src,a,b,js in events:
        put(src+2)
        if src>=0:
            put(len(a))
            for v in a+b:put(v+2**59)
        put(len(js))
        for mark,bands in js:
            put(mark)
            put(len(bands))
            for k,cs in bands:
                put(k)
                put(len(cs))
                for n in cs:put(n)
    out.write_bytes(buf)

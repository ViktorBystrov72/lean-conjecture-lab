"""Build the untrusted traces and Lean declarations for individual domains."""
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

from emit import binary

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OUTPUT = ROOT / "ConjectureLab/Pack18/Verified"
CERTS = HERE / "certificates"


def name(i, k):
    return f"Leaf{i}_{k}"


def header(i, k, n):
    return f"""module

public import ConjectureLab.Pack18.Shared{max(n,64)}
public import ConjectureLab.Pack18.GuardRead

/-! Terminal domain {k} of rack class {i}. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.{name(i,k)}
open Clip Guard

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

"""


def end(i, k, resolves):
    return f"""theorem done : Leaf {i} {k} :=
  leaf (i:={i}) (cs:=(regions {i}).getD {k} []) ({resolves})
    (by decide +kernel) (by decide +kernel)

end ConjectureLab.Pack18.Verified.{name(i,k)}
"""


def run(q, search, output=OUTPUT, *, sparse, seed=None, extra=(), certs=CERTS):
    i,k,mask,start,n,r,t,tol,cuts,*guard = q
    obj = name(i,k)
    cert = certs / (obj+".p18")
    text = header(i,k,n)
    with TemporaryDirectory() as tmp:
        trace = Path(tmp) / "trace"
        boxes = Path(tmp) / "boxes"
        args = [search,mask,*map(str,(start,n,r,t,*cuts))]
        env = dict(os.environ, SMALL=tol, OUT=str(trace), BOXES=str(boxes))
        if seed:
            from seeds import initialize
            key, size = initialize(env, seed, tmp)
            assert key == mask and size == start
        proc = subprocess.run(args,env=env,capture_output=True,text=True,check=True)
        print(obj,proc.stdout.strip(),flush=True)
        empty = proc.stdout.split()[3]!="-1"
        assert empty == (not guard)
        binary(trace,cert,int(mask,16),cuts)
        path = (CERTS / cert.name).relative_to(ROOT)
        if empty:
            text += f'#check18 bad "{path}"\n\n'
            text += end(i,k,"empty_resolves bad")
        else:
            from guards import materialize
            text += materialize(q,boxes,path)
    if extra:
        marker = f"end ConjectureLab.Pack18.Verified.{obj}"
        for j in extra:
            addition = end(i,j,"empty_resolves bad" if empty else "guarded ready checked")
            addition = addition.replace("theorem done :", f"theorem done{j} :")
            text = text.replace(marker,addition.split("end ConjectureLab.")[0]+marker)
    if seed:
        source = "ConjectureLab.Pack18.Verified."+seed
        text = text.replace("Pack18.Shared","Pack18.Access")
        text = text.replace("ConjectureLab.Pack18.GuardRead", source)
        text = text.replace("#check18",f"#branch18 {source}").replace("#bound18",f"#corners18 {source}")
    elif sparse:
        text=text.replace("Pack18.Shared","Pack18.Access").replace("Pack18.GuardRead","Pack18.SparseRead")
        text=text.replace("#check18","#exclude18").replace("#bound18","#enclose18")
    (output / (obj+".lean")).write_text(text)

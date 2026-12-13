"""Reproduce rows shared between overlapping families of closed domains."""
import json
import os
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from leaf import CERTS, HERE, OUTPUT, ROOT
from emit import binary


def recipes():
    return json.loads((HERE / "seeds.json").read_text())


def initialize(env, name, tmp):
    mask, initial, size, steps, final, tolerance, cuts = recipes()[name]
    seed = Path(tmp) / "seed"
    seed.write_text(" ".join(map(str,[initial,size,steps,final,tolerance,len(cuts)//3,*cuts]))+"\n")
    env["SEED_IN"] = str(seed)
    return mask, size


def make(name, search, output=OUTPUT, certs=CERTS):
    mask, initial, size, steps, final, tolerance, cuts = recipes()[name]
    cert = certs / (name+".p18")
    with TemporaryDirectory() as tmp:
        trace = Path(tmp) / "trace"
        env = dict(os.environ, SMALL=tolerance, OUT=str(trace))
        args = [search,mask,*map(str,[initial,size,steps,final,*cuts])]
        proc = subprocess.run(args,env=env,capture_output=True,text=True,check=True)
        assert proc.stdout.split()[3]=="-1"
        print(name, proc.stdout.strip(),flush=True)
        binary(trace,cert,int(mask,16),cuts)
    (output / (name+".lean")).write_text(f"""module

public import ConjectureLab.Pack18.Access{max(64,size)}
public import ConjectureLab.Pack18.BranchRead

/-! Certified rows on a common domain before adding branch restrictions. -/
@[expose] public section
namespace ConjectureLab.Pack18.Verified.{name}

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000000
set_option Elab.async false

#seed18 "{(CERTS / cert.name).relative_to(ROOT)}"

end ConjectureLab.Pack18.Verified.{name}
""")

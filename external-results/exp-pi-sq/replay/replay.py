"""Fresh Lean replay of the LTS exp(pi^2) goal from an exported LogAI proof.

Use lake env python with the formal-conjectures module built. Requires Python 3.11+,
zstandard, the pinned formal-conjectures checkout, and Lean 4.33.1.
The build and the input certificate are kept separate from the LTS checkout.
"""
from pathlib import Path
import hashlib
import os
import subprocess
import sys
import tarfile
import zstandard

FC = "9097e2f90e66d2f6244209cb1c07f7120d17ec53"
CERT = "f66954bbf25e458e594b08dceabfd5dd90b3409b6e3390f8449bad1801c80995"
STREAM = "780823f697eb69552d701d87f171d534e517410115be58e4c3dd53db58bc3529"
PARSE = "1f943b5cc776eece6d528937b976509c8bd57d10bc69a39b1c119bfb6d664286"
EXPORT = "6e9f24262253678960b05b8392a1774a3cbf36b21ed2fc1b834906659b8ca95a"
HERE = Path(__file__).resolve().parent

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()

def validate(path, expected):
    if digest(path) != expected:
        raise ValueError("input digest mismatch for " + path.name)

def one_file(archive, suffix, expected):
    entries = [m for m in archive.getmembers() if m.isfile() and m.name.endswith("/" + suffix)]
    if len(entries) != 1:
        raise ValueError("expected one " + suffix)
    data = archive.extractfile(entries[0]).read()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("unexpected contents of " + suffix)
    return data

def run(folder, *args, **opts):
    return subprocess.run(args, check=True, cwd=folder, **opts)

def run_replay(fc, archive, exporter, dest):
    out = dest.resolve()
    out.mkdir(exist_ok=False)
    target = fc / "FormalConjectures/Wikipedia/Transcendental.lean"
    if hashlib.sha256(target.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != "fe5323e3da9f79fb3950535bd66b5f23fbab410a266eac99d98af76f7c8751bf":
        raise ValueError("wrong target module for " + FC)
    if "version 4.33.1," not in run(fc,"lean","--version",capture_output=True).stdout.decode():
        raise ValueError("expected Lean 4.33.1")
    validate(archive, CERT)
    stream = out / "upstream.ndjson"
    with tarfile.open(archive, "r:") as bundle, stream.open("wb") as target:
        src = bundle.extractfile("alaoglu-erdos-certificate/proof.ndjson.zst")
        zstandard.ZstdDecompressor().copy_stream(src, target)
    validate(stream, STREAM)
    with tarfile.open(exporter, "r:gz") as sources:
        parser = one_file(sources, "Export/Parse.lean", PARSE)
        writer = one_file(sources, "Export.lean", EXPORT)
    (out/"Export").mkdir()
    (out/"Export"/"Parse.lean").write_bytes(parser)
    # The environment made by replay lives in the kernel's constant map.
    (out/"KernelExport.lean").write_bytes(writer.replace(b".env.find?", b".env.toKernelEnv.find?"))
    (out/"ReplayProof.lean").write_bytes((HERE/"ReplayProof.lean").read_bytes())
    (out/"JointImplication.lean").write_bytes((HERE/"JointImplication.lean").read_bytes())
    (out/"lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
    (out/"lakefile.toml").write_text('''name = "jointcheck"

[[lean_lib]]
name = "Export"
globs = ["Export.+"]

[[lean_lib]]
name = "KernelExport"

[[lean_exe]]
name = "replayproof"
root = "ReplayProof"
supportInterpreter = true
''', encoding="utf-8")
    run(out, "lake", "build", "replayproof")
    run(fc, "lean", "--root="+str(out), "-o", out/"JointImplication.olean",
        out/"JointImplication.lean")
    exe = out/".lake"/"build"/"bin"/("replayproof.exe" if os.name == "nt" else "replayproof")
    env = os.environ.copy()
    env["LEAN_PATH"] = str(out) + os.pathsep + env["LEAN_PATH"]
    joint = out/"joint.ndjson"
    with joint.open("wb") as sink, (out/"kernel.log").open("wb") as log:
        run(fc,exe,stream,stdout=sink,stderr=log,env=env)
    print((out/"kernel.log").read_text(encoding="utf-8"))
    print("Joint export SHA-256", digest(joint))

if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit("Usage: replay.py FC_DIR CERTIFICATE_TAR LEAN4EXPORT_TAR_GZ FRESH_OUTPUT_DIR")
    run_replay(*(Path(x).resolve() for x in sys.argv[1:]))

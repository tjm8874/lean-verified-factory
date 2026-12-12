"""Capture once on a discrete NVIDIA host. Read only the safetensors header."""
import csv
from datetime import datetime, timezone
import json
from pathlib import Path
import struct
import subprocess
import sys

model = Path(sys.argv[1])
config = json.loads((model / "config.json").read_text())["text_config"]
with (model / "model-00001-of-00001.safetensors").open("rb") as f:
    header = json.loads(f.read(struct.unpack("<Q", f.read(8))[0]))
sizes = {k: b - a for k, t in header.items() if k != "__metadata__"
         for a, b in [t["data_offsets"]]}
layers = [0] * config["num_hidden_layers"]
for name, size in sizes.items():
    if ".experts." in name:
        layers[int(name.split(".")[3])] += size
assert min(layers) > 0
head = sizes["model.llm.unembed.weight"]
start = datetime.now(timezone.utc)
rows = subprocess.check_output(["nvidia-smi", "--query-gpu=index,name,memory.free,memory.total",
                                "--format=csv,noheader,nounits"], text=True)
host = next(int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()
            if line.startswith("MemAvailable:"))
print(json.dumps(dict(utc=start.isoformat(), host_available_KiB=host,
    gpu=[dict(index=int(i), name=n, free_MiB=int(a), total_MiB=int(b))
         for i, n, a, b in csv.reader(rows.splitlines(), skipinitialspace=True)],
    model=model.name, expert_bytes=layers, head_bytes=head,
    fixed_bytes=sum(sizes.values()) - sum(layers) - head,
    config={k: config[k] for k in ("num_hidden_layers", "num_key_value_heads",
                                   "head_dim", "n_routed_experts")}), indent=2))

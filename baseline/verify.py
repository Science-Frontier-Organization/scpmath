"""Offline regeneration of the six mathematical baseline groups."""
from pathlib import Path
import sys,json
if not __debug__:raise SystemExit("Run with assertions enabled")
root=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(root/'src'))
import algebra,budget,cutoffs
x=dict(scalar=algebra.audit(),observation=algebra.observation(),
       hidden=algebra.hidden_scores(),cutoffs=cutoffs.test(),
       sameSign=cutoffs.same_sign(),budget=budget.study())
assert json.loads(json.dumps(x,allow_nan=False))==json.loads((root/'data'/'formal.json').read_bytes())
print("Verified baseline",sorted(x))

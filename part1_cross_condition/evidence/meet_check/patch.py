"""Adds a counter to meet() in the named verifier files (used for evidence/meet_check; copies only, never the saved as_run files)."""
import sys
OLD = "def meet(a, b): return FI(np.maximum(a.lo, b.lo), np.minimum(a.hi, b.hi))"
NEW = '''def meet(a, b):
    r = FI(np.maximum(a.lo, b.lo), np.minimum(a.hi, b.hi))
    _MC['calls'] += 1; _MC['elems'] += int(np.size(r.lo)); e = r.lo > r.hi
    _MC['empty'] += int(np.count_nonzero(e)); _MC['nan'] += int(np.count_nonzero(np.isnan(r.lo) | np.isnan(r.hi)))
    if e.any(): _MC['max_gap'] = max(_MC['max_gap'], float(np.max((r.lo - r.hi)[e])))
    return r
# MEET-CHECK instrumentation (added 2 Dec 2026, copy only): counts empty intersections and NaNs from meet()
import atexit as _ax, json as _js
_MC = dict(calls=0, elems=0, empty=0, nan=0, max_gap=0.0)
_MC_OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'meet_counts', sys.argv[2] + '.json'); _MC_SCRIPT = os.path.basename(__file__)
def _mc_dump():
    open(_MC_OUT, 'w').write(_js.dumps(dict(name=sys.argv[2], script=_MC_SCRIPT, **_MC)))
_ax.register(_mc_dump)'''
for f in sys.argv[1:]:
    s = open(f).read(); assert s.count(OLD) == 1, f; open(f, 'w').write(s.replace(OLD, NEW)); print('patched', f)

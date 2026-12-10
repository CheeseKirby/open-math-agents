"""Validate and summarize disjoint leading-digit replay checkpoints, not Lean certificates."""
from collections import defaultdict
from pathlib import Path
from math import comb, factorial
import argparse, json, re
parse = argparse.ArgumentParser()
parse.add_argument('roots', nargs='*', default=['.'])
parse.add_argument('--format', choices=('json','text'), default='text')
args=parse.parse_args()
def st(n,k):
    if n==0:return int(k==0)
    if k<1:return 0
    return k*st(n-1,k)+st(n-1,k-1)
def expected(k,d):
    n=comb(10,k)*factorial(k)*st(10,k)//10
    return n, n*(9 if d==9 else 19-k)
patterns=['A292569_cxx_[1-9]*_[0-9].json','A292569_cxx_fast_[1-9]*_[0-9].json','A292569_cover_*_completed_leading_*.json']
rec=defaultdict(dict)
for root in map(Path,args.roots):
    for pt in patterns:
        for f in sorted(root.glob(pt)):
            with f.open(encoding='utf-8-sig') as h:p=json.load(h)
            if 'digit_count' in p:
                k,d,n,h=p['digit_count'],p['first_digit'],p['suffixes'],p['sha256_through_digit']
            else:
                k,d,n,h=int(f.name.split('_')[2]),p['leadingDigit'],p['n'],p['witnessCoverSha256ThroughDigit']
                assert p['minR']//10**9==p['maxR']//10**9==d,(f,'leading range mismatch')
            assert 1<=k<=10 and 0<=d<=9 and re.fullmatch('[a-f0-9]{64}',h),(f,'invalid key or hash')
            assert (n,p['tests'])==expected(k,d),(f,'coverage count mismatch')
            rec[k].setdefault(d,[]).append({'file':f.name,'count':n,'tests':p['tests'],'sha256':h})
groups=[]
for k in sorted(rec):
    by=rec[k]
    groups.append({'digit_count':k,'completed_leading':sorted(by),'coverage_complete':len(by)==10,
                   'suffixes':sum(by[d][0]['count'] for d in by),
                   'tests':sum(by[d][0]['tests'] for d in by),
                   'replays_by_leading':dict(sorted(by.items()))})
if args.format=='json':
    print(json.dumps({'scope':'Disjoint confirmed computational checkpoint domains; no Lean claim.','groups':groups},indent=2))
else:
    for g in groups:
        print('k={digit_count} leading={completed_leading} tests={tests:,} full={coverage_complete}'.format(**g))

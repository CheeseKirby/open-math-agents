from pathlib import Path
import json, re, sys
disk=Path('.')
def js(k,d):
 return disk/f'A292569_cover_{k}_completed_leading_{d}.json'
def cc(k,d,dirname='.',old=False):
 return disk/dirname/f"A292569_cxx_{'' if old else 'fast_'}{k}_{d}.json"
ns={5:128595600,6:345144240,7:355622400,8:136080000,9:16329600}
prefer={}
for k in ns:
 for d in range(10):
  if k==5: picks=[js(k,d)] if d<4 else [cc(k,d)]
  elif k==6: picks=[js(k,d)] if d==0 else ([cc(k,d)] if d<6 else [cc(k,d,'late6'),cc(k,d)])
  elif k in (7,8):
   picks=[cc(k,d,old=(k==8 and d==0))] if d<5 else ([cc(k,d,f'mid{k}'),cc(k,d)] if d==5 else ([cc(k,d,'late'+str(k)),cc(k,d)] if d<9 else [cc(k,d,f'last{k}'),cc(k,d,f'late{k}'),cc(k,d)]))
  else:picks=[js(k,d)] if d<6 else [cc(k,d,'late9')]
  prefer[k,d]=picks
results=[];missing=[]
for (k,d),picks in prefer.items():
 path=next((p for p in picks if p.exists()),None)
 if path is None:
  missing.append([k,d]);continue
 x=json.loads(path.read_text(encoding='utf-8-sig'))
 assert x.get('digit_count',k)==k and x.get('first_digit',x.get('leadingDigit'))==d
 n=x.get('suffixes',x.get('n'))
 h=x.get('sha256_through_digit',x.get('witnessCoverSha256ThroughDigit'))
 assert n==ns[k] and x['tests']==n*(9 if d==9 else 19-k) and re.fullmatch('[a-f0-9]{64}',h)
 assert x.get('fallback',x.get('fallbackSoFar'))==0
 results.append({'distinct_padded_digits':k,'leading_digit':d,'suffixes':n,'tests':x['tests'],'replay_file':str(path),'cumulative_witness_sha256':h})
already=[
 {'distinct_padded_digits_at_most':4,'suffixes':178652800,'tests':2578728969,'replay':'A292569_four_digits.cjs','cumulative_witness_sha256':'623c529eb507fdaacd59d03f636e9ee745df2f840598dfa48bf85a3b2177c232'},
 {'distinct_padded_digits':10,'suffixes':3628800,'tests':32659200,'replay':'A292569_ten_distinct.cjs','cumulative_witness_sha256':'9933d2afcc314e808cee71ecb7a6f2cdc7234ccbd077d2881fb841b7ed3e10a6'}]
summary={'missing':missing,'confirmed_suffixes':sum(r['suffixes'] for r in already+results),'confirmed_higher_prefix_tests':sum(r['tests'] for r in already+results)}
if '--replay-check' in sys.argv:
 four=json.loads(Path('../A292569_four_digits_results.json').read_text())
 allten=json.loads(Path('../A292569_ten_distinct_results.json').read_text())
 nohigh=json.loads(Path('../../ten-digit-replay/verification-replayed.json').read_text())
 assert four['checked']==2578728969 and not four['fallback'] and four['witnessIndexSha256']==already[0]['cumulative_witness_sha256']
 assert allten['tests']==32659200 and not allten['failed'] and allten['witnessIndexSha256']==already[1]['cumulative_witness_sha256']
 assert nohigh['n']==3265920 and not nohigh['fail'] and nohigh['sha256']=='e98c13378fc86780ce06de3c21129f7747f9d5685e462e99d41185eb5498194c'
 assert not missing
if not missing:
 assert summary['confirmed_suffixes']==10**10 and summary['confirmed_higher_prefix_tests']==121381059609
 summary['separate_no_high_pandigital_cases']=3265920
 summary['combined_tests']=121384325529
 summary['scope']='Complete arithmetic replay of the stated sufficient conditions, not a full Lean proof.'
 Path('A292569_complete_arithmetic_manifest.json').write_text(json.dumps(dict(summary,previous_replays=already,leading_digit_checkpoints=results),indent=2)+'\n')
print(json.dumps(summary))

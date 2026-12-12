'use strict'
// Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
// Run inside the matching Lean environment. No network or external packages.
// Usage: lake env node path/to/Verify.cjs path/to/projects/acs12
const fs = require('node:fs')
const path = require('node:path')
const os = require('node:os')
const crypto = require('node:crypto')
const {spawnSync} = require('node:child_process')
const assert = require('node:assert/strict')
const sha = buf => crypto.createHash('sha256').update(buf).digest('hex')
if (!process.argv[2]) throw Error('Expected the upstream projects/acs12 directory.')
const source = path.resolve(process.argv[2])
const base = '4b489a4cf5273b2309d0cc32219ba3aa0ac4a10c'
const manifest = fs.readFileSync(path.join(source, 'MANIFEST.sha256'))
assert.equal(sha(manifest),'dccafca514ba4bf9f3466bff5ec854547e3a9e4028257532ffb76569a96599b2',
  'Unexpected upstream manifest. Use the specified commit and unmodified line endings.')
const hashes = new Map(manifest.toString().trim().split(/\r?\n/).map(l => l.split(/ +/).reverse()))
const files = new Map()
function visit(k) {
  if (files.has(k)) return
  assert.match(k,/^(?:ACS12|CenteredCircle)(?:\.\w+)+$/)
  const name = k.replaceAll('.', '/') + '.lean'
  const bytes = fs.readFileSync(path.join(source, name))
  assert.equal(sha(bytes), hashes.get(name), 'Source hash mismatch for '+name)
  const s = bytes.toString().replace(/\r/g,'')
  for (const [,dep] of s.matchAll(/^\s*(?:public )?import\s+([\w.]+)/gm)) {
    if (!dep.startsWith('Mathlib')) visit(dep)
  }
  files.set(k,s)
}
visit('ACS12.LowRigidity')
assert.equal(files.size,88)
console.log('Verified 88 module hashes from '+base)
const lean = process.env.LEANEXE || 'lean'
const version = spawnSync(lean, ['--version'], {encoding:'utf8',windowsHide:true})
if (version.status !== 0 || !version.stdout.includes('version 4.33.1,')) {
  throw Error('Expected Lean 4.33.1. Check the project toolchain.')
}
console.log(version.stdout.trim())
const work = fs.mkdtempSync(path.join(os.tmpdir(),'chenciner7-'))
console.log('Fresh build directory',work)
const lookup = (process.env.LEAN_PATH || '').split(path.delimiter).filter(Boolean)
  .map(p=>path.resolve(p))
const env = {...process.env, LEAN_PATH:[work,...lookup].join(path.delimiter)}
const observed = new Set()
function check(name, code, saveOlean = false) {
  const file = name+'.lean'
  fs.writeFileSync(path.join(work,file), code)
  const args = ['-j','4',...(saveOlean ? ['-o',name+'.olean'] : []),file]
  console.log('Checking', file, 'SHA256',sha(code))
  const run = spawnSync(lean,args,{cwd:work,env,encoding:'utf8',windowsHide:true,maxBuffer:16*1024*1024})
  const log = (run.stdout || '') + (run.stderr || '')
  fs.writeFileSync(path.join(work,name+'.log'),log)
  if (run.error || run.status !== 0 || /sorryAx|declaration uses .*sorry|error:/.test(log)) {
    throw Error(run.error || ('Lean failed in '+file+'. See '+path.join(work,name+'.log')))
  }
  for (const [,decl,values] of log.matchAll(/'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]/g)) {
    const used = values.split(',').map(x=>x.trim()).filter(Boolean)
    assert.ok(used.every(x=>['propext','Classical.choice','Quot.sound'].includes(x)),decl)
    console.log('Audited',decl,used.join(', '))
    observed.add(decl)
  }
}

// Compatibility edits apply to tactic invocations only. Upstream files stay read-only.
// Coalesce imports into five successive modules, keeping each source in its own section.
function adapt(k,v) {
  v=v.replace(/\bconvert /g,'convert! ').replace(/\b(simpa\b[^\n]*?) using (?![!])/g,'$1 using! ')
   .replaceAll('[integral_zero]', '[Pi.zero_apply, integral_zero]')
   .replaceAll('(hg.mul hexp).aestronglyMeasurable','(hg.mul hexp).aestronglyMeasurable\n  simp only [Pi.mul_apply] at *')
   .replaceAll('  simp only [Pi.mul_apply] at *\n  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu','  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu\n  simp only [Pi.mul_apply]')
   .replace('  dsimp at hc\n  nlinarith','  try dsimp at hc\n  nlinarith')
  v=v.replaceAll('[integral_zero,','[Pi.zero_apply, integral_zero,')
    .replaceAll('  dsimp at he2','  try dsimp at he2').replace('dsimp [rationalPair] <;> push_cast','(try dsimp [rationalPair]) <;> push_cast')
  if(k==='ACS12.GammaStrip')v=v.replace("hprod, one_mul]\n  rfl","hprod, one_mul]")
  if(k==='CenteredCircle.AnchoredSource')v=v.replace("intro j\n  dsimp only\n  congr 1\n  push_cast","intro j\n  push_cast\n  congr 1")
  v=v.replaceAll('[imagePotential, integral_zero]', '[imagePotential, Pi.zero_apply, integral_zero]')
  v=v.replaceAll('[imageMoment, integral_zero]', '[imageMoment, Pi.zero_apply, integral_zero]').replaceAll('[imageSlope, integral_zero]', '[imageSlope, Pi.zero_apply, integral_zero]')
  if(k==='ACS12.GammaDefectSampling')v=v.replaceAll('densityPolynomial] using\n','densityPolynomial] using!\n').replace('    dsimp only at h\n    linear_combination h','    linear_combination h')
  if(k==='ACS12.GammaBoundary')v=v.replace('Real.sin_gt_sub_cube hx hx₁','Real.sin_gt_sub_cube hx')
  return v
}

const cuts = [0,16,34,52,70,88]
for (let a=0; a<cuts.length-1; a++) {
  let s = a ? 'import Batch'+(a-1)+'\n' : 'import Mathlib\n'
  for (const [k,v] of [...files].slice(cuts[a],cuts[a+1])) {
    s += '\n-- MODULE '+k+'\nsection\n'+adapt(k,v).replace(/^import .*$/gm,'')+'\nend\n'
  }
  if (a === 4) s += '\n#print axioms ACS12.Configuration.rigidity_low\n'
  check('Batch'+a,s,true)
}
for (const f of ['ChencinerSeven','HeptagonAudit','NewtonianBound']) {
  check(f,fs.readFileSync(path.join(__dirname,f+'.lean'),'utf8'))
}
for (const n of ['ACS12.Configuration.rigidity_low','ChencinerSeven.rigidity',
  'HeptagonAudit.example_central','HeptagonAudit.reverse_labels','HeptagonAudit.fixed_order_false',
  'Chenciner7.Newtonian.line_identity','Chenciner7.Newtonian.line_bound',
  'Chenciner7.Newtonian.scalar_exclusion','Chenciner7.Newtonian.periodic_bound']) {
  assert.ok(observed.has(n),'Missing audit for '+n)
}
console.log('PASS',observed.size,'distinct declarations audited.')

// Optional checks against the two exact LTS statement proposals.
// Only the import and the indicated theorem hole (or its negation) change.
if (process.argv[3]) {
  const ns = 'OMA.Physics.centered_cocircular_central_configurations_seven_bodies'
  const pr = (n, hash) => {
    const s = fs.readFileSync(path.join(process.argv[3], n+'.lean'), 'utf8')
      .replace(/\r\n/g, '\n')
    assert.equal(sha(s), hash, 'Statement has changed in PR #'+n)
    console.log('Checking PR #'+n+' statement SHA256',hash)
    return s.replace(/^import Mathlib\n/,'')
  }
  const yes = pr(227380,'65ace41553806134ba81ba4e8e711d237c08460fc32321d10f4caba51fda5947')
    .replace('\n  sorry\n','\n  exact ChencinerSeven.rigidity m q hm hq hdistinct hcenter hcentral\n')
  const no = pr(238773,'e5c012051961aa65907b681276873f9c4a5dd2f1bbc21cb10b36b0033b87e85c')
    .replace('theorem main :\n','theorem literalCounterexample : ¬ (\n')
    .replace(' := by\n  sorry\n',') := by\n  exact HeptagonAudit.fixed_order_false\n')
  const proof = f => fs.readFileSync(path.join(__dirname, f+'.lean'),'utf8')
  check('Compare', [proof('ChencinerSeven'),proof('HeptagonAudit').replace(/^import Mathlib\n/,''),
    yes, no, '#print axioms '+ns+'.main', '#print axioms '+ns+'.literalCounterexample\n'].join('\n'))
  for (const n of ['main','literalCounterexample']) assert.ok(observed.has(ns+'.'+n))
  console.log('PASS both statement comparisons.')
}

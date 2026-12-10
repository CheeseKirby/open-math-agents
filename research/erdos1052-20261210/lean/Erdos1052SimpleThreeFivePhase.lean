import Mathlib.Algebra.Field.ZMod
import Erdos1052UnitaryProduct

namespace Freemath.Erdos1052

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem pow_four_odd_rem25 (A : ℕ) (hA : Odd A) :
    (4^A+1)%25=5*(A%5) := by
  obtain ⟨k,rfl⟩ := hA
  have ih (i : ℕ) : ((16:ZMod 25)^i)=1+15*(i:ZMod 25) := by
    induction i with
    | zero => norm_num
    | succ i hi =>
      rw [pow_succ,hi,Nat.cast_succ]
      calc
        _ = 1+15*((i:ZMod 25)+1)+(225:ZMod 25)*(i:ZMod 25) := by ring
        _ = _ := by rw [show (225:ZMod 25)=0 by decide,zero_mul,add_zero]
  have hz : (((4:ℕ)^(2*k+1)+1 : ℕ):ZMod 25) =
      ((5*(2*k+1):ℕ):ZMod 25) := by
    push_cast
    rw [pow_add,pow_mul]
    change (16:ZMod 25)^k * 4 + 1 = 5 * (2 * (k:ZMod 25) + 1)
    rw [ih]
    calc
      _ = 5*(2*(k:ZMod 25)+1)+50*(k:ZMod 25) := by ring
      _ = _ := by rw [show (50:ZMod 25)=0 by decide,zero_mul,add_zero]
  have hv := congrArg ZMod.val hz
  simp only [ZMod.val_natCast] at hv
  change (4^(2*k+1)+1)%25=(5*(2*k+1))%(5*5) at hv
  rw [Nat.mul_mod_mul_left] at hv
  exact hv

private theorem log_ratio_five (x : ZMod 5) (h₀ : x ≠ 0) (h₁ : x+1 ≠ 0) :
    x + 1 = x * 2^x.val := by
  have hv := ZMod.natCast_zmod_val x
  have ht := ZMod.val_lt x
  interval_cases hx : x.val <;> norm_num at hv
  · exact (h₀ hv.symm).elim
  · rw [← hv]; decide
  · rw [← hv]; decide
  · rw [← hv]; decide
  · exact (h₁ (by rw [← hv]; decide)).elim

/-- An exact mod-five test for a balanced exponent block after stripping 3 and 5. -/
theorem simple_three_five_phase_core {s : Finset ℕ} (f : ℕ → ℕ) {A : ℕ}
    (hA : Odd A) (hf : ∀ p ∈ s, (f p : ZMod 5) ≠ 0)
    (he : 4*(4^A+1)*(∏ p ∈ s, (f p+1))=5*4^A*(∏ p ∈ s, f p)) :
    (A:ZMod 5) * 2^(∑ p ∈ s, (f p : ZMod 5).val) = 1 := by
  let B := (4^A+1)/5
  have hb : 4^A+1=5*B := by
    have hh := pow_four_odd_rem25 A hA
    dsimp [B]
    omega
  have hbmod : B%5=A%5 := by
    have hh := pow_four_odd_rem25 A hA
    rw [hb] at hh
    omega
  have hc : 4*B*(∏ p ∈ s, (f p+1))=4^A*(∏ p ∈ s,f p) := by
    rw [hb] at he
    have h : 5*(4*B*(∏ p ∈ s, (f p+1)))=5*(4^A*(∏ p ∈ s,f p)) := by
      convert he using 1 <;> ring
    omega
  have hz := congrArg (fun t : ℕ => (t:ZMod 5)) hc
  push_cast at hz
  have hp : (4:ZMod 5)^A = -1 := by
    obtain ⟨k,rfl⟩ := hA
    rw [pow_add,pow_mul,show (4:ZMod 5)^2=1 by decide,one_pow,one_mul,pow_one]
    decide
  have hbz : (B:ZMod 5)=(A:ZMod 5) := by
    apply ZMod.val_injective 5
    simpa only [ZMod.val_natCast] using hbmod
  rw [hp,hbz,show (4:ZMod 5)= -1 by decide] at hz
  let x (p : ℕ) := (f p : ZMod 5)
  have hm : (∏ p ∈ s,x p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  have hprod : (A:ZMod 5)*(∏ p ∈ s,(x p+1))=(∏ p ∈ s,x p) := by
    change (-1:ZMod 5)*(A:ZMod 5)*(∏ p ∈ s,(x p+1))=
      (-1:ZMod 5)*(∏ p ∈ s,x p) at hz
    simpa only [neg_one_mul,neg_mul,neg_inj,one_mul] using hz
  have hplus : ∀ p ∈ s, x p+1 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    intro h
    rw [h,mul_zero] at hprod
    exact hm hprod.symm
  have hfactor : (∏ p ∈ s,(x p+1))=(∏ p ∈ s,x p)*2^(∑ p ∈ s,(x p).val) := by
    calc
      _ = ∏ p ∈ s,(x p*2^(x p).val) := Finset.prod_congr rfl
        (fun p hp => log_ratio_five (x p) (hf p hp) (hplus p hp))
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  rw [hfactor] at hprod
  change (A:ZMod 5)*2^(∑ p ∈ s,(x p).val)=1
  apply mul_right_cancel₀ hm
  calc
    _ = (A:ZMod 5)*((∏ p ∈ s,x p)*2^(∑ p ∈ s,(x p).val)) := by ring
    _ = _ := by simpa only [one_mul] using hprod

#print axioms simple_three_five_phase_core
/-- For a unitary perfect number with 3 and 5 both simple,
the remaining prime-power rows determine the odd half-exponent modulo five. -/
theorem unitaryPerfect_simple_three_five_phase {n A : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n,d)=n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (h2 : n.factorization 2=2*A) (hA : Odd A) :
    (A:ZMod 5) * 2^(∑ p ∈ ((n.primeFactors.erase 5).erase 3).erase 2,
      ((p^(n.factorization p):ℕ):ZMod 5).val) = 1 := by
  let S := n.primeFactors
  let s := ((S.erase 5).erase 3).erase 2
  let f (p : ℕ) := p^(n.factorization p)
  have h3d : (3:ℕ)∣n := by simpa [h3] using Nat.ordProj_dvd n 3
  have h5d : (5:ℕ)∣n := by simpa [h5] using Nat.ordProj_dvd n 5
  have h3m : 3∈S := Nat.mem_primeFactors.mpr ⟨by decide,h3d,hn.ne'⟩
  have h5m : 5∈S := Nat.mem_primeFactors.mpr ⟨by decide,h5d,hn.ne'⟩
  have h2m : 2∈S := Nat.mem_primeFactors.mpr
    ⟨by decide,(unitaryPerfect_even n hn hP).two_dvd,hn.ne'⟩
  have h3s : 3∈S.erase 5 := Finset.mem_erase.mpr ⟨by decide,h3m⟩
  have h2s : 2∈(S.erase 5).erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_erase.mpr ⟨by decide,h2m⟩⟩
  have hsplit (g : ℕ → ℕ) :
      (∏ p ∈ S,g p)=g 5*(g 3*(g 2*(∏ p ∈ s,g p))) := by
    conv_lhs => rw [← Finset.mul_prod_erase S g h5m]
    rw [Finset.mul_prod_erase _ g h2s, Finset.mul_prod_erase _ g h3s]
  have hprod : (∏ p ∈ S,(f p+1))=2*(∏ p ∈ S,f p) := by
    rw [(unitaryPerfect_product_iff n hn).1 hP]
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  have h2f : f 2=4^A := by rw [show f 2=2^(n.factorization 2) from rfl,h2,pow_mul]; rfl
  have h3f : f 3=3 := by simp [f,h3]
  have h5f : f 5=5 := by simp [f,h5]
  rw [hsplit (fun p => f p+1),hsplit f] at hprod
  rw [h2f,h3f,h5f] at hprod
  have he : 4*(4^A+1)*(∏ p ∈ s,(f p+1))=5*4^A*(∏ p ∈ s,f p) := by
    have hx :
        6*(4*(4^A+1)*(∏ p ∈ s,(f p+1)))=6*(5*4^A*(∏ p ∈ s,f p)) := by
      convert hprod using 1 <;> ring
    omega
  apply simple_three_five_phase_core f hA _ he
  intro p hp
  have hp1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
  have hp2 := Finset.mem_erase.mp hp1
  have hpr := (Nat.mem_primeFactors.mp hp2.2).1
  unfold f
  push_cast
  apply pow_ne_zero
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff p 5).1 hz
  rcases (Nat.dvd_prime hpr).1 hd with h | h
  · omega
  · exact hp2.1 h.symm

#print axioms unitaryPerfect_simple_three_five_phase

/-- If A is even, the unique 5-receipt is on an odd row rather than
the binary row. Its residue modulo 25 is determined by the other rows. -/
theorem simple_three_five_even_half_phase_core {s : Finset ℕ} (f : ℕ → ℕ)
    {A : ℕ} (hA : Even A) (hf : ∀ p ∈ s, (f p : ZMod 5) ≠ 0)
    (he : 4*(4^A+1)*(∏ p ∈ s, (f p+1))=5*4^A*(∏ p ∈ s,f p)) :
    ∃ p ∈ s, 5 ∣ f p+1 ∧
      (((f p+1)/5:ℕ):ZMod 5) * 2^(∑ q ∈ s.erase p, (f q : ZMod 5).val) = 3 ∧
      (∀ q ∈ s.erase p, ¬ 5 ∣ f q+1) := by
  let x (p : ℕ) : ZMod 5 := f p
  have hpow : (4:ZMod 5)^A=1 := by
    obtain ⟨k,hk⟩ := hA
    rw [show A=2*k by omega,pow_mul,show (4:ZMod 5)^2=1 by decide,one_pow]
  have hz := congrArg (fun t : ℕ => (t:ZMod 5)) he
  push_cast at hz
  rw [hpow] at hz
  have hzero : (∏ p ∈ s,(x p+1))=0 := by
    change (4:ZMod 5)*(1+1)*(∏ p ∈ s,(x p+1)) = 5*1*(∏ p ∈ s,x p) at hz
    rw [show (5:ZMod 5)=0 by decide,zero_mul,zero_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by decide)
  obtain ⟨p,hps,hp⟩ := Finset.prod_eq_zero_iff.mp hzero
  have hpneg : x p = -1 := by linear_combination hp
  have hdiv : 5 ∣ f p+1 := (ZMod.natCast_eq_zero_iff (f p+1) 5).mp
    (by push_cast; exact hp)
  let B := (f p+1)/5
  have hb : f p+1 = 5*B := by
    dsimp [B]
    omega
  let M : ℕ := ∏ q ∈ s.erase p,f q
  let P : ℕ := ∏ q ∈ s.erase p,(f q+1)
  rw [← Finset.mul_prod_erase _ (fun i => f i+1) hps,
    ← Finset.mul_prod_erase _ f hps, hb] at he
  have hEq : 4*(4^A+1)*B*P=4^A*f p*M := by
    have h : 5*(4*(4^A+1)*B*P)=5*(4^A*f p*M) := by
      dsimp only [P,M]
      convert he using 1 <;> ring
    omega
  have hcast := congrArg (fun t : ℕ => (t:ZMod 5)) hEq
  push_cast at hcast
  change 4*((4:ZMod 5)^A+1)*(B:ZMod 5)*(P:ZMod 5)=(4:ZMod 5)^A*x p*(M:ZMod 5) at hcast
  rw [hpow,hpneg,show (4:ZMod 5)*(1+1)=3 by decide,one_mul] at hcast
  have heq : (B:ZMod 5)*(P:ZMod 5)=3*(M:ZMod 5) := by
    calc
      _ = ((2:ZMod 5)*3)*(B:ZMod 5)*(P:ZMod 5) := by
        rw [show (2:ZMod 5)*3=1 by decide,one_mul]
      _ = 2*(3*(B:ZMod 5)*(P:ZMod 5)) := by ring
      _ = _ := by rw [hcast,← mul_assoc,show (2:ZMod 5)*(-1)=3 by decide]
  have hP : (P:ZMod 5)=∏ q ∈ s.erase p,(x q+1) := by simp [P,x]
  have hM : (M:ZMod 5)=∏ q ∈ s.erase p,x q := by simp [M,x]
  have hm : (M:ZMod 5)≠0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr fun q hq => hf q (Finset.mem_erase.mp hq).2
  have hPN : (P:ZMod 5)≠0 := by
    intro hh
    rw [hh,mul_zero] at heq
    exact hm ((mul_eq_zero.mp heq.symm).resolve_left (by decide))
  have hxN : ∀ q ∈ s.erase p,x q+1≠0 := by
    rw [hP] at hPN
    exact Finset.prod_ne_zero_iff.mp hPN
  have hfactor : (P:ZMod 5) =
      (M:ZMod 5)*2^(∑ q ∈ s.erase p,(x q).val) := by
    rw [hP,hM]
    calc
      _ = ∏ q ∈ s.erase p,(x q*2^(x q).val) := Finset.prod_congr rfl
        (fun q hq => log_ratio_five (x q) (hf q (Finset.mem_erase.mp hq).2) (hxN q hq))
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  refine ⟨p,hps,hdiv,?_,?_⟩
  · rw [hfactor] at heq
    change (B:ZMod 5)*2^(∑ q ∈ s.erase p,(x q).val)=3
    apply mul_right_cancel₀ hm
    calc
      _ = (B:ZMod 5)*((M:ZMod 5)*2^(∑ q ∈ s.erase p,(x q).val)) := by ring
      _ = _ := heq
  · intro q hq hd
    apply hxN q hq
    have hz := (ZMod.natCast_eq_zero_iff (f q+1) 5).mpr hd
    push_cast at hz
    exact hz

#print axioms simple_three_five_even_half_phase_core

/-- When 4 divides the binary exponent, the 5-receipt from a single odd row is fixed modulo 25 by the other rows. -/
theorem unitaryPerfect_simple_three_five_even_half_phase {n A : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n,d)=n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (h2 : n.factorization 2=2*A) (hA : Even A) :
    let s := ((n.primeFactors.erase 5).erase 3).erase 2
    let f (p : ℕ) := p^(n.factorization p)
    ∃ p ∈ s, 5 ∣ f p+1 ∧
      (((f p+1)/5:ℕ):ZMod 5) * 2^(∑ q ∈ s.erase p, (f q : ZMod 5).val) = 3 ∧
      (∀ q ∈ s.erase p, ¬ 5 ∣ f q+1) := by
  let S := n.primeFactors
  let s := ((S.erase 5).erase 3).erase 2
  let f (p : ℕ) := p^(n.factorization p)
  have h3d : (3:ℕ)∣n := by simpa [h3] using Nat.ordProj_dvd n 3
  have h5d : (5:ℕ)∣n := by simpa [h5] using Nat.ordProj_dvd n 5
  have h3m : 3∈S := Nat.mem_primeFactors.mpr ⟨by decide,h3d,hn.ne'⟩
  have h5m : 5∈S := Nat.mem_primeFactors.mpr ⟨by decide,h5d,hn.ne'⟩
  have h2m : 2∈S := Nat.mem_primeFactors.mpr
    ⟨by decide,(unitaryPerfect_even n hn hP).two_dvd,hn.ne'⟩
  have h3s : 3∈S.erase 5 := Finset.mem_erase.mpr ⟨by decide,h3m⟩
  have h2s : 2∈(S.erase 5).erase 3 := Finset.mem_erase.mpr
    ⟨by decide,Finset.mem_erase.mpr ⟨by decide,h2m⟩⟩
  have hsplit (g : ℕ → ℕ) :
      (∏ p ∈ S,g p)=g 5*(g 3*(g 2*(∏ p ∈ s,g p))) := by
    conv_lhs => rw [← Finset.mul_prod_erase S g h5m]
    rw [Finset.mul_prod_erase _ g h2s, Finset.mul_prod_erase _ g h3s]
  have hprod : (∏ p ∈ S,(f p+1))=2*(∏ p ∈ S,f p) := by
    rw [(unitaryPerfect_product_iff n hn).1 hP]
    rw [Nat.prod_primeFactors_pow_factorization hn.ne']
  have h2f : f 2=4^A := by rw [show f 2=2^(n.factorization 2) from rfl,h2,pow_mul]; rfl
  have h3f : f 3=3 := by simp [f,h3]
  have h5f : f 5=5 := by simp [f,h5]
  rw [hsplit (fun p => f p+1),hsplit f] at hprod
  rw [h2f,h3f,h5f] at hprod
  have he : 4*(4^A+1)*(∏ p ∈ s,(f p+1))=5*4^A*(∏ p ∈ s,f p) := by
    have hx :
        6*(4*(4^A+1)*(∏ p ∈ s,(f p+1)))=6*(5*4^A*(∏ p ∈ s,f p)) := by
      convert hprod using 1 <;> ring
    omega
  exact simple_three_five_even_half_phase_core f hA (by
    intro p hp
    have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have h2 := Finset.mem_erase.mp h1
    have hp' := (Nat.mem_primeFactors.mp h2.2).1
    unfold f
    push_cast
    apply pow_ne_zero
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 5).1 hz
    rcases (Nat.dvd_prime hp').1 hd with h | h
    · omega
    · exact h2.1 h.symm) he

#print axioms unitaryPerfect_simple_three_five_even_half_phase

end Freemath.Erdos1052


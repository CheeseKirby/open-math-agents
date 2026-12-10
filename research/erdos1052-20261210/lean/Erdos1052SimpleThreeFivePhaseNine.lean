import Mathlib.Algebra.Field.ZMod
import Erdos1052UnitaryProduct

open scoped BigOperators
namespace Freemath.Erdos1052

/-- The mod-nine phase filter for the reduced simple-3,5 balance.
Here t records the three possibilities 1,4,7 for each row modulo nine. -/
theorem simple_three_five_phase_nine_core {s : Finset ℕ} (f t : ℕ → ℕ)
    {A h : ℕ} (hs : s.card = 2*h)
    (ht : ∀ p ∈ s, t p < 3)
    (hx : ∀ p ∈ s, (f p : ZMod 9) = 1+3*(t p : ZMod 9))
    (he : 4*(4^A+1)*(∏ p ∈ s, (f p+1))=5*4^A*(∏ p ∈ s,f p)) :
    (A+h+∑ p ∈ s,t p)%3=1 := by
  let x (p : ℕ) : ZMod 9 := f p
  have hrow (p : ℕ) (hp : p∈s) : x p+1=x p*(2*4^(t p)) := by
    have h := ht p hp
    change (f p : ZMod 9)+1=(f p : ZMod 9)*(2*4^(t p))
    rw [hx p hp]
    interval_cases t p <;> decide
  have hunit (p : ℕ) (hp : p∈s) : x p*(2-x p)=1 := by
    have h := ht p hp
    change (f p : ZMod 9)*(2-(f p : ZMod 9))=1
    rw [hx p hp]
    interval_cases t p <;> decide
  have hu : IsUnit (∏ p ∈ s,x p) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨∏ p ∈ s, (2-x p), ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one hunit
  let T := ∑ p ∈ s,t p
  let M : ZMod 9 := ∏ p ∈ s,x p
  have hproj : (∏ p ∈ s,(x p+1))=M*4^(h+T) := by
    calc
      _ = ∏ p ∈ s,(x p*(2*4^(t p))) := Finset.prod_congr rfl hrow
      _ = _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
          Finset.prod_pow_eq_pow_sum,hs,pow_mul,show (2:ZMod 9)^2=4 by decide]
        simp [M,T,pow_add]
  let q : ZMod 9 := 4^A
  have hq (j : ℕ) : (4 : ZMod 9)^j=4^(j%3) := by
    conv_lhs => rw [← Nat.mod_add_div j 3,pow_add,pow_mul,
      show (4:ZMod 9)^3=1 by decide,one_pow,mul_one]
  have hpoly : (4:ZMod 9)*(q+1)*4=5*q^2 := by
    dsimp [q]
    rw [hq A]
    have hr := Nat.mod_lt A (by decide : 0<3)
    interval_cases A%3 <;> decide
  have hz := congrArg (fun i : ℕ => (i:ZMod 9)) he
  push_cast at hz
  change 4*(q+1)*(∏ p ∈ s,(x p+1))=5*q*M at hz
  rw [hproj] at hz
  have hU5 : IsUnit (5:ZMod 9) := IsUnit.of_mul_eq_one 2 (by decide)
  have hU4 : IsUnit (4:ZMod 9) := IsUnit.of_mul_eq_one 7 (by decide)
  have hU : IsUnit (5*q*M) := (hU5.mul (hU4.pow A)).mul hu
  have hx4 : q*4^(h+T)=4 := by
    apply hU.mul_right_cancel
    calc
      _ = (4*(q+1)*4)*(M*4^(h+T)) := by rw [hpoly]; ring
      _ = (4*(q+1)*(M*4^(h+T)))*4 := by ring
      _ = _ := by rw [hz]; ring
  change (4:ZMod 9)^A*4^(h+T)=4 at hx4
  rw [← pow_add,← add_assoc,hq (A+h+T)] at hx4
  have hr := Nat.mod_lt (A+h+T) (by decide : 0<3)
  interval_cases (A+h+T)%3 <;> first | exact False.elim ((by decide : (4:ZMod 9)^0≠4) hx4) | rfl | exact False.elim ((by decide : (4:ZMod 9)^2≠4) hx4)

#print axioms simple_three_five_phase_nine_core
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Derive the ternary phase without a separate row-parity or residue hypothesis. -/
theorem simple_three_five_phase_nine_from_balance {s : Finset ℕ} (f : ℕ → ℕ)
    {A : ℕ}
    (hf : ∀ p ∈ s, (f p : ZMod 3) ≠ 0)
    (he : 4*(4^A+1)*(∏ p ∈ s, (f p+1))=5*4^A*(∏ p ∈ s,f p)) :
    (A+s.card/2+∑ p ∈ s,(f p%9-1)/3)%3=1 := by
  let x (p : ℕ) := (f p : ZMod 3)
  have hcast := congrArg (fun i : ℕ => (i:ZMod 3)) he
  push_cast at hcast
  have hl : (4:ZMod 3)*(4^A+1)=2 := by
    rw [show (4:ZMod 3)=1 by decide,one_pow]
    decide
  have hr : (5:ZMod 3)*4^A=2 := by
    rw [show (4:ZMod 3)=1 by decide,one_pow]
    decide
  rw [hl,hr] at hcast
  have hEq : (∏ p ∈ s,(x p+1))=∏ p ∈ s,x p :=
    mul_left_cancel₀ (by decide : (2:ZMod 3) ≠ 0) hcast
  have hNonzero : ∀ p ∈ s, x p+1 ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mp
    rw [hEq]
    exact Finset.prod_ne_zero_iff.mpr hf
  have hx (p : ℕ) (hp : p∈s) : x p=1 := by
    have hv := ZMod.natCast_zmod_val (x p)
    have hb := ZMod.val_lt (x p)
    interval_cases h : (x p).val <;> norm_num at hv
    · exact (hf p hp hv.symm).elim
    · exact hv.symm
    · exact (hNonzero p hp (by rw [← hv]; decide)).elim
  have htwo : (2:ZMod 3)^s.card=1 := by
    have hLeft : (∏ p ∈ s,(x p+1))=(2:ZMod 3)^s.card := by
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro p hp
      rw [hx p hp]
      decide
    rw [hLeft,Finset.prod_eq_one hx] at hEq
    exact hEq
  have hs : s.card=2*(s.card/2) := by
    rcases Nat.even_or_odd s.card with ⟨k,hk⟩ | ⟨k,hk⟩
    · omega
    · rw [hk,pow_add,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow,one_mul,pow_one] at htwo
      exact (by decide : (2:ZMod 3)≠1) htwo |>.elim
  let t (p : ℕ) := (f p%9-1)/3
  apply simple_three_five_phase_nine_core f t hs _ _ he
  · intro p hp
    have h := Nat.mod_lt (f p) (by decide : 0<9)
    dsimp [t]
    omega
  · intro p hp
    have hv := congrArg ZMod.val (hx p hp)
    change (f p : ZMod 3).val=(1:ZMod 3).val at hv
    rw [ZMod.val_natCast] at hv
    change f p%3=1 at hv
    have hm := Nat.mod_mod_of_dvd (f p) (by decide : 3∣9)
    have hb := Nat.mod_lt (f p) (by decide : 0<9)
    have heq : f p%9=1+3*t p := by
      dsimp [t]
      omega
    rw [← ZMod.natCast_zmod_val (f p : ZMod 9),ZMod.val_natCast,heq]
    push_cast
    rfl

#print axioms simple_three_five_phase_nine_from_balance

/-- For a unitary perfect number with 3 and 5 both simple, the remaining
rows determine the half of the even binary exponent modulo three. -/
theorem unitaryPerfect_simple_three_five_phase_nine {n A : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n,d)=n)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1)
    (h2 : n.factorization 2=2*A) :
    (A+(((n.primeFactors.erase 5).erase 3).erase 2).card/2+
        ∑ p ∈ ((n.primeFactors.erase 5).erase 3).erase 2,
          (p^(n.factorization p)%9-1)/3)%3 = 1 := by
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
  apply simple_three_five_phase_nine_from_balance f _ he
  intro p hp
  have hp1 := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
  have hpr := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp1.2).2).1
  unfold f
  push_cast
  apply pow_ne_zero
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff p 3).1 hz
  rcases (Nat.dvd_prime hpr).1 hd with h | h
  · omega
  · exact hp1.1 h.symm

#print axioms unitaryPerfect_simple_three_five_phase_nine

end Freemath.Erdos1052


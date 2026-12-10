import Mathlib
import Erdos1052UnitaryProduct

namespace Freemath.Erdos1052

set_option maxHeartbeats 60000

private theorem residue_three_one (x : ZMod 3) (h : x ≠ 0) (h' : x+1 ≠ 0) : x=1 := by
  have hlt := ZMod.val_lt x
  have he := ZMod.natCast_zmod_val x
  have h0 : x.val ≠ 0 := by
    intro hr
    rw [hr, Nat.cast_zero] at he
    exact h he.symm
  have h2 : x.val ≠ 2 := by
    intro hr
    rw [hr] at he
    have h2x : x=(2:ZMod 3) := he.symm
    exact h' (by rw [h2x]; decide)
  have h1 : x.val=1 := by omega
  rw [h1,Nat.cast_one] at he
  exact he.symm

theorem unitaryPerfect_simple_three_five_odd_count_even {n : ℕ}
    (hn : 0<n) (hP : (∑ d ∈ properUnitaryDivisors n, d) = n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1) :
    Even (n.primeFactors.erase 2).card := by
  let s := (n.primeFactors.erase 5).erase 3
  let f (p : ℕ) := p^(n.factorization p)
  let g (p : ℕ) := f p+1
  have h3d : (3:ℕ)∣n := by
    have h := Nat.ordProj_dvd n 3
    simpa [h3] using h
  have h5d : (5:ℕ)∣n := by
    have h := Nat.ordProj_dvd n 5
    simpa [h5] using h
  have h3mem : 3∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,h3d,hn.ne'⟩
  have h5mem : 5∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,h5d,hn.ne'⟩
  have h2mem : 2∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,(unitaryPerfect_even n hn hP).two_dvd,hn.ne'⟩
  have h3erase : 3∈n.primeFactors.erase 5 :=
    Finset.mem_erase.mpr ⟨by decide,h3mem⟩
  have splitProd (v : ℕ → ℕ) :
      (∏ p ∈ n.primeFactors,v p) = v 5 * v 3 * ∏ p ∈ s, v p := by
    calc
      _ = v 5 * (∏ p ∈ n.primeFactors.erase 5,v p) :=
        (Finset.mul_prod_erase _ _ h5mem).symm
      _ = v 5 * (v 3 * ∏ p ∈ s,v p) :=
        congrArg (fun u => v 5 * u) (Finset.mul_prod_erase _ v h3erase).symm
      _ = _ := by rw [mul_assoc]
  have hn1 : (∏ p ∈ n.primeFactors,f p)=n :=
    (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hn2 : (∏ p ∈ n.primeFactors,g p)=2*n :=
    (unitaryPerfect_product_iff n hn).1 hP
  rw [splitProd f] at hn1
  rw [splitProd g] at hn2
  have h5f : f 5=5 := by simp [f,h5]
  have h3f : f 3=3 := by simp [f,h3]
  have h5g : g 5=6 := by simp [g,h5f]
  have h3g : g 3=4 := by simp [g,h3f]
  rw [h5f,h3f] at hn1
  rw [h5g,h3g] at hn2
  have he : 4*(∏ p ∈ s,g p)=5*(∏ p ∈ s,f p) := by omega
  have heZ := congrArg (fun x:ℕ => (x:ZMod 3)) he
  push_cast at heZ
  let X (p:ℕ) : ZMod 3 := ((f p : ℕ) : ZMod 3)
  have xne (p:ℕ) (hp:p∈s) : X p ≠ 0 := by
    have hps := (Finset.mem_erase.mp hp)
    have hpp := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hps.2).2).1
    dsimp [X,f]
    push_cast
    apply pow_ne_zero
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff p 3).1 hz
    rcases (Nat.dvd_prime hpp).1 hd with h | h
    · omega
    · exact hps.1 h.symm
  have B0 : (∏ p∈s,X p) ≠ 0 := Finset.prod_ne_zero_iff.mpr xne
  have he' : (4:ZMod 3)*(∏ p∈s,(X p+1))=5*(∏ p∈s,X p) := by
    simpa [g,X,Nat.cast_add] using heZ
  have A0 : (∏ p∈s,(X p+1)) ≠ 0 := by
    intro h
    rw [h,mul_zero] at he'
    exact B0 ((mul_eq_zero.mp he'.symm).resolve_left (by decide))
  have one (p : ℕ) (hp : p∈s) : X p=1 :=
    residue_three_one _ (xne p hp) (Finset.prod_ne_zero_iff.mp A0 p hp)
  have hA : (∏ p∈s,(X p+1))=(2:ZMod 3)^s.card := by
    calc
      _ = ∏ _ ∈ s,(2:ZMod 3) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [one p hp]
        decide
      _ = _ := Finset.prod_const _
  have hB : (∏ p∈s,X p)=1 := Finset.prod_eq_one one
  have hup : (2:ZMod 3)^s.card=2 := by
    rw [hA,hB,show (4:ZMod 3)=1 by decide,show (5:ZMod 3)=2 by decide,
      one_mul,mul_one] at he'
    exact he'
  have oddS : Odd s.card := by
    rcases Nat.even_or_odd s.card with ⟨i,hi⟩ | h
    · have hI : s.card=2*i := by omega
      rw [hI,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow] at hup
      exact False.elim ((show (1:ZMod 3)≠2 by decide) hup)
    · exact h
  have hC := Finset.card_erase_of_mem h2mem
  have hD := Finset.card_erase_of_mem h5mem
  have hE := Finset.card_erase_of_mem h3erase
  change s.card=(n.primeFactors.erase 5).card-1 at hE
  have hpos : 0<(n.primeFactors.erase 5).card := Finset.card_pos.mpr ⟨3,h3erase⟩
  rcases oddS with ⟨j,hj⟩
  refine ⟨j+1,?_⟩
  omega

#print axioms unitaryPerfect_simple_three_five_odd_count_even
end Freemath.Erdos1052

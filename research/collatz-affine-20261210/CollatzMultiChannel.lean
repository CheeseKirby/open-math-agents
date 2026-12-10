import Mathlib
open Function
namespace CollatzMultiChannel
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shifted_odd (z : ℕ) (h : z % 2 = 1) :
    step z + 1 = (3 * (z + 1)) / 2 := by
  unfold step
  split_ifs <;> omega

private theorem odd_prefix (j d : ℕ) (hd : 0 < d) :
    (step^[j]) (2^j*d-1) + 1 = 3^j*d := by
  induction j generalizing d with
  | zero => simp; omega
  | succ j ih =>
    rw [iterate_succ_apply]
    have hp : 0 < 2^j*d := Nat.mul_pos (by positivity) hd
    have H : (2:ℕ)^(j+1)*d = 2*(2^j*d) := by rw [pow_succ]; ring
    rw [H]
    have E' : step (2*(2^j*d)-1) = 2^j*(3*d)-1 := by
      have h := shifted_odd (2*(2^j*d)-1) (by omega)
      have e : 2^j*(3*d)=3*(2^j*d) := by ring
      omega
    -- The first odd step replaces d by 3d.
    have h := ih (3*d) (by omega)
    rw [E']
    rw [pow_succ]
    convert h using 1; ring

private theorem even_step (z : ℕ) (hz : z % 2 = 0) : step z = z/2 := by
  simp [step,hz]

/-- The odd channel k=2r+1.  Here a=j-k is the odd-run length for the smaller start. -/
theorem odd_channel (a r d n : ℕ)
    (hd : d % 3 = 0) (hp : 0 < d)
    (hn : n = 2^(a+(2*r+1))*d-1)
    (hx2 : ((step^[a+(2*r+1)]) n) % 4 = 2) :
    ∃ m w : ℕ, m = 2^a*d-1 ∧ 0 < m ∧ m < n ∧ m % 3 = 2 ∧ w % 3 = 2 ∧
      (step^[2+a]) m = w ∧
      (step^[2+(a+(2*r+1))]) n = 3^(2*r+2)*w+(3^(2*r+2)-1)/4 := by
  let m := 2^a*d-1
  let x := (step^[a+(2*r+1)]) n
  let y := (step^[a]) m
  let P : ℕ := 3^(2*r+1)
  have hshort : y+1=3^a*d := odd_prefix a d hp
  have hlong : x+1=3^(a+(2*r+1))*d := by simpa only [x, hn] using odd_prefix (a+(2*r+1)) d hp
  have hxy : x+1=P*(y+1) := by rw [hlong,hshort,pow_add]; dsimp [P]; ring
  have hmP : 0 < 2^a*d := by positivity
  have hm3 : (2^a*d)%3=0 := by rw [Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod]
  have hy3 : (3^a*d)%3=0 := by rw [Nat.mul_mod, hd, Nat.mul_zero, Nat.zero_mod]
  have hcp : 1 < (2:ℕ)^(2*r+1) := by
    rw [pow_succ]
    have hpow : 0 < (2:ℕ)^(2*r) := by positivity
    omega
  have hn2 : n=2^a*d*2^(2*r+1)-1 := by rw [hn,pow_add]; congr 1; ring
  have hmn : m<n := by
    rw [hn2]
    have h := Nat.mul_le_mul_left (2^a*d) (show 2 ≤ (2:ℕ)^(2*r+1) by omega)
    dsimp [m]
    omega
  have p4 : P%4=3 := by
    change 3^(2*r+1)%4=3
    rw [pow_succ, pow_mul, Nat.mul_mod, show (3:ℕ)^2=9 by decide, Nat.pow_mod]
    norm_num
  change x%4=2 at hx2
  have Y4 : y%4=0 := by
    have e := congrArg (· % 4) hxy
    rw [Nat.add_mod x 1, hx2, Nat.mul_mod P, p4, Nat.add_mod y 1] at e
    omega
  let w := y/4
  have ey : y=4*w := by dsimp [w]; omega
  have ew3 : w%3=2 := by omega
  have x2 : x%2=0 := by omega
  have xi : (x/2)%2=1 := by omega
  refine ⟨m,w,rfl,by dsimp [m]; omega,hmn,by dsimp [m]; omega,ew3,?_,?_⟩
  · rw [iterate_add_apply]
    change step (step y) = w
    rw [even_step y (by omega),even_step (y/2) (by omega)]
    omega
  · rw [iterate_add_apply]
    change step (step x) = _
    rw [even_step x x2]
    unfold step
    split_ifs with hh
    · omega
    · have hQ : (3:ℕ)^(2*r+2) = 3*P := by rw [show 2*r+2 = 2*r+1+1 by omega,pow_succ]; dsimp [P]; ring
      rw [hQ]
      have hb : (3*P-1)%4=0 := by omega
      have e1 : x+1 = P*(4*w+1) := by rw [hxy,ey]
      have e2 : P*(4*w+1) = 4*(P*w)+P := by ring
      have e3 : 3*P*w = 3*(P*w) := by ring
      omega

private theorem pow_two_mod3_ne (j : ℕ) : (2:ℕ)^j % 3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Nat.mul_mod]
    norm_num only [Nat.reduceMod]
    omega

private theorem prod_mod3 (j d : ℕ) (h : (2:ℕ)^j*d % 3 = 0) : d%3=0 := by
  rw [Nat.mul_mod] at h
  have e := pow_two_mod3_ne j
  rcases (show (2:ℕ)^j%3=1 ∨ (2:ℕ)^j%3=2 by omega) with hr | hr <;>
    rw [hr] at h <;> omega

private theorem factor_prefix (j n : ℕ)
    (h : ∀ i < j, (step^[i]) n % 2 = 1) :
    ∃ d : ℕ, 0 < d ∧ n+1=2^j*d := by
  induction j generalizing n with
  | zero => exact ⟨n+1, by omega, by simp⟩
  | succ j ih =>
    have h0 : n%2=1 := h 0 (by omega)
    have h1 : ∀ i < j, (step^[i]) (step n) % 2 = 1 := by
      intro i hi
      rw [← iterate_succ_apply]
      exact h (i+1) (by omega)
    obtain ⟨d,hd,he⟩ := ih (step n) h1
    have hs := shifted_odd n h0
    have hs' : 2*(step n+1)=3*(n+1) := by omega
    have hs'' : 2^(j+1)*d=3*(n+1) := by rw [pow_succ, ← hs', he]; ring
    have hp : d%3=0 := prod_mod3 (j+1) d (by rw [hs'',Nat.mul_mod]; simp)
    refine ⟨d/3, by omega, ?_⟩
    have E : (2:ℕ)^(j+1)*d = 3*((2:ℕ)^(j+1)*(d/3)) := by
      conv_lhs => rw [show d = 3*(d/3) by omega]
      ring
    omega

/-- Every odd channel is available from the actual initial parity itinerary. -/
theorem odd_channel_from_run (a r n : ℕ)
    (hn : n % 9 = 5)
    (h : ∀ i < a+(2*r+1), (step^[i]) n % 2 = 1)
    (hx2 : ((step^[a+(2*r+1)]) n) % 4 = 2) :
    ∃ m w : ℕ, m = (n+1)/2^(2*r+1)-1 ∧ 0 < m ∧ m < n ∧ m % 3 = 2 ∧ w % 3 = 2 ∧
      (step^[2+a]) m = w ∧
      (step^[2+(a+(2*r+1))]) n = 3^(2*r+2)*w+(3^(2*r+2)-1)/4 := by
  obtain ⟨d,hd,he⟩ := factor_prefix _ n h
  have hmod : d%3=0 := prod_mod3 _ d (by rw [← he]; omega)
  have em : (n+1)/2^(2*r+1) = 2^a*d := by
    rw [he,pow_add,show (2:ℕ)^a*2^(2*r+1)*d=2^(2*r+1)*(2^a*d) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  simpa only [em] using odd_channel a r d n hmod hd (by omega) hx2

example : (step^[24]) 2975 = 11 ∧ (step^[21]) 371 = 11 := by decide
example : (step^[24]) 510143 = 200 ∧ (step^[19]) 15941 = 200 := by decide
private theorem not_ends_in_four (j n : ℕ)
    (hodd : ∀ i < j, (step^[i]) n % 2 = 1)
    (he : ((step^[j]) n) % 4 = 2) :
    ¬ ∃ i : ℕ, (∀ t < i, (step^[t]) n % 2 = 1) ∧ (step^[i]) n % 4 = 0 := by
  rintro ⟨i, h, hi⟩
  rcases lt_trichotomy i j with hl | eq | hg
  · have hd := hodd i hl
    omega
  · subst i
    omega
  · have hd := h j hg
    omega

def H2Start (n : ℕ) : Prop := 1 < n ∧
  n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223,
      231, 239, 251, 255] : List ℕ) ∧
  n % 9 = 5 ∧ n % 2187 ≠ 410 ∧ n % 2187 ≠ 1139 ∧
  ¬ (∃ j : ℕ, (∀ i < j, (step^[i]) n % 2 = 1) ∧ (step^[j]) n % 4 = 0)

theorem example_k3 : H2Start 2975 ∧
    (∀ i < 5, (step^[i]) 2975 % 2 = 1) ∧ (step^[5]) 2975 = 22598 ∧
    (step^[24]) 2975 = 11 ∧ (step^[21]) 371 = 11 := by
  have ho : ∀ i < 5, (step^[i]) 2975 % 2 = 1 := by
    intro i hi
    interval_cases i <;> decide
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,
    not_ends_in_four 5 2975 ho (by decide)⟩,ho,by decide,by decide,by decide⟩

theorem example_k5 : H2Start 510143 ∧
    (∀ i < 6, (step^[i]) 510143 % 2 = 1) ∧ (step^[6]) 510143 = 5810858 ∧
    (step^[24]) 510143 = 200 ∧ (step^[19]) 15941 = 200 := by
  have ho : ∀ i < 6, (step^[i]) 510143 % 2 = 1 := by
    intro i hi
    interval_cases i <;> decide
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,
    not_ends_in_four 6 510143 ho (by decide)⟩,ho,by decide,by decide,by decide⟩

#print axioms odd_channel_from_run
#print axioms example_k3
#print axioms example_k5
end CollatzMultiChannel


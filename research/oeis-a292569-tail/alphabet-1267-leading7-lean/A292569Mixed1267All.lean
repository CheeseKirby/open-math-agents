import A292569AllThreePilot019
import A292569Mixed1267Hard
namespace OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Mixed1267All
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns
open OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.GenericPilot
open OMA.S_oeis_a292569

private def D : List Nat := [1,2,6,7]
private def bad4 : List Nat := [1111,1116,1161,1611,1667,1677,2111,2217,6111,6112,6121,6211,6611,7111,7717]
private def y4 : List Nat := [7612,6127,6712,2761,6217,7261,1267,7126,6172,2167,1762,2176,7621,1276]
private def ok4 (s : Nat) : Bool := (y4.any (pass 4 1 1 s D)) || bad4.contains s
private def bad5 : List Nat := [11111,21111,61111,66111]
private def y5 : List Nat := [62371,61237,60721,20167,61720,21367,26170,71236,63712,67123]
private def ok5 (s : Nat) : Bool := (y5.any (pass 5 1 1 s D)) || bad5.contains s
private def bad6 : List Nat := [111111,211111,611111]
private def y6 : List Nat := [203167,618207,271360,132067,210367]
private def ok6 (s : Nat) : Bool := (y6.any (pass 6 1 1 s D)) || bad6.contains s
private theorem join4 (f : Nat → Bool) (k a : Nat)
    (h1 : (words D k (10*a+1)).all f = true)
    (h2 : (words D k (10*a+2)).all f = true)
    (h6 : (words D k (10*a+6)).all f = true)
    (h7 : (words D k (10*a+7)).all f = true) :
    (words D (k+1) a).all f = true := by
  rw [words,D]
  simp only [D] at h1 h2 h6 h7
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.all_append,
    h1,h2,h6,h7,Bool.and_self]
private theorem ck11 : (words D 2 11).all ok4 = true := by decide
private theorem ck12 : (words D 2 12).all ok4 = true := by decide
private theorem ck16 : (words D 2 16).all ok4 = true := by decide
private theorem ck17 : (words D 2 17).all ok4 = true := by decide
private theorem ck21 : (words D 2 21).all ok4 = true := by decide
private theorem ck22 : (words D 2 22).all ok4 = true := by decide
private theorem ck26 : (words D 2 26).all ok4 = true := by decide
private theorem ck27 : (words D 2 27).all ok4 = true := by decide
private theorem ck61 : (words D 2 61).all ok4 = true := by decide
private theorem ck62 : (words D 2 62).all ok4 = true := by decide
private theorem ck66 : (words D 2 66).all ok4 = true := by decide
private theorem ck67 : (words D 2 67).all ok4 = true := by decide
private theorem ck71 : (words D 2 71).all ok4 = true := by decide
private theorem ck72 : (words D 2 72).all ok4 = true := by decide
private theorem ck76 : (words D 2 76).all ok4 = true := by decide
private theorem ck77 : (words D 2 77).all ok4 = true := by decide
private theorem ck1 : (words D 3 1).all ok4 = true := join4 ok4 2 1 ck11 ck12 ck16 ck17
private theorem ck2 : (words D 3 2).all ok4 = true := join4 ok4 2 2 ck21 ck22 ck26 ck27
private theorem ck6 : (words D 3 6).all ok4 = true := join4 ok4 2 6 ck61 ck62 ck66 ck67
private theorem ck7 : (words D 3 7).all ok4 = true := join4 ok4 2 7 ck71 ck72 ck76 ck77
private theorem all4 : (words D 4 0).all ok4 = true := join4 ok4 3 0 ck1 ck2 ck6 ck7
private def lifts (q : Nat) (L : List Nat) : List Nat := D.flatMap fun d => L.map fun x => d*q+x
private theorem all5 : (lifts (10^4) bad4).all ok5 = true := by decide
private theorem all6 : (lifts (10^5) bad5).all ok6 = true := by decide
private theorem split (n k : Nat) (hk : k≤10)
    (hs : ∀ x<10, pad 10 n x → x∈D) :
    n%10^k ∈ words D k 0 := by
  have he := Nat.mod_add_div n (10^k)
  have hR : ∀ x<10, pad k (n%10^k) x → x∈D := by
    intro x hx ho
    apply hs x hx
    apply pad_extend hk
    rw [← he,pad_add_power]
    exact ho
  simpa using word_mem D k 0 (n%10^k) (Nat.mod_lt _ (by positivity)) hR

private def Goal (n d : Nat) (t : Bool) : Prop :=
  ∃ m<10^10, Pandigital m ∧ ∀ x<10,
        if n+m<10^10 then
          pad 10 n x → (pad 10 n 9 ∨ x≠(if t then 9 else d)) → pad 10 (n+m) x
        else (pad 10 n x ∨ x=d ∨ (t=true ∧ x=9)) →
          x≠d+1 → (t=true → x≠0) → pad 10 (n+m-10^10) x

private theorem win {n k d : Nat} {t : Bool} {Y : List Nat}
    (hn : n<8000000000) (hk : k≤10)
    (hs : ∀ x<10, pad 10 n x → x∈D)
    (hp : Y.any (pass k 1 1 (n%10^k) D) = true) : Goal n d t := by
  have e : n%10^k+10^k*(n/10^k)=n := Nat.mod_add_div n (10^k)
  obtain ⟨m, _, hhi, hpm, hc⟩ := witnessed hp
  have carry : n%10^k+10^k*(n/10^k)+m<10^10 := by rw [e]; norm_num at *; omega
  have fs : ∀ x<10, pad 10 (n%10^k+10^k*(n/10^k)) x → x∈D := by rw [e]; exact hs
  have out := h2_from_low_prefix (k := k) (M := m) (A := fun x => x∈D)
    hk (by norm_num at *; omega) hpm fs (d := d) (t := t) (by
      intro x hx hh
      rw [if_pos carry] at hh
      exact hc x hh)
  simpa only [Goal,e] using out

private theorem lift (n k : Nat) (L : List Nat) (hk : k<10)
    (hs : ∀ x<10, pad 10 n x → x∈D)
    (h : n%10^k ∈ L) : n%10^(k+1)∈lifts (10^k) L := by
  have w := column k 10 n hk
  have hd := hs _ (Nat.mod_lt _ (by decide)) w
  simp only [lifts,List.mem_flatMap,List.mem_map]
  refine ⟨(n/10^k)%10, hd, n%10^k, h, ?_⟩
  rw [pow_succ]
  have e := Nat.mod_add_div (n% (10^k*10)) (10^k)
  rw [Nat.mod_mul_right_mod] at e
  rw [Nat.mod_mul_right_div_self] at e
  simpa [Nat.mul_comm, Nat.add_comm] using e

private def targets : List (List Nat) := [[0,2,6,7],[1,2,3,6,7,9],[1,2,4,6,7,9],[1,2,5,7,9],[1,2,6,7,8]]
private def sel (d : Nat) (t : Bool) : Nat :=
  ([0,1,1,1,1,1,1,1,2,2,3,3,1,1,1,1,4,4] : List Nat)[2*d+(if t then 1 else 0)]!
private def req (d : Nat) (t : Bool) (x : Nat) : Prop :=
  (x∈D ∨ x=d ∨ (t=true ∧ x=9)) ∧ x≠d+1 ∧ (t=true → x≠0)
private theorem sel_bound (d : Nat) (t : Bool) (hd : d<9) : sel d t < 5 := by
  interval_cases d <;> cases t <;> decide
private theorem dom (d : Nat) (t : Bool) (x : Nat)
    (hd : d<9) (hx : x<10) (h : req d t x) : x∈targets[sel d t]! := by
  interval_cases d <;> cases t <;> interval_cases x <;>
    first | decide | exact False.elim (by simpa [req,D] using h)

private def ov (a : Nat) : Bool :=
  (List.range 5).all fun j =>
    ([[1267],[912367],[124679],[123579],[12678]] : List (List Nat))[j]!.any (pass 6 3 9 a targets[j]!)
private theorem finish (n d : Nat) (t : Bool) (hn : 7000000000≤n)
    (hu : n<8000000000) (hd : d<9)
    (hs : ∀ x<10, pad 10 n x → x∈D)
    (ha : n%10^6 ∈ bad6) (ht : t=false ∨ ¬pad 10 n 9) : Goal n d t := by
  let a := n%10^6
  let j := sel d t
  by_cases hh : a=611111
  · let z := (n/10^6)%10
    let q := n/10^7
    have hz := hs z (Nat.mod_lt _ (by decide)) (column 6 10 n (by decide))
    have e : 1000000*z+611111+10000000*q=n := by dsimp [q,z,a] at *; omega
    have fs : ∀ x<10, pad 10 (1000000*z+611111+10000000*q) x → x∈D := by rw [e]; exact hs
    have h := Mixed1267.mixed1267_hard_h2 z q hz (by dsimp [q]; omega) (by dsimp [q]; omega) fs d hd t (by rw [e]; exact ht)
    simpa only [Goal,e] using h
  · have hab : a=111111 ∨ a=211111 := by
      change a∈bad6 at ha
      simp only [bad6,List.mem_cons,List.not_mem_nil,or_false] at ha
      tauto
    have p : ov a = true := by rcases hab with h|h <;> rw [h] <;> decide
    have v := List.all_eq_true.mp p j (List.mem_range.mpr (sel_bound d t hd))
    obtain ⟨m, hlo, hhi, hp, hc⟩ := witnessed v
    have e : a+10^6*(n/10^6)=n := Nat.mod_add_div n (10^6)
    have carry : ¬a+10^6*(n/10^6)+m<10^10 := by rw [e]; norm_num at *; omega
    have fs : ∀ x<10, pad 10 (a+10^6*(n/10^6)) x → x∈D := by rw [e]; exact hs
    have endp := h2_from_low_prefix (k := 6) (M := m) (A := fun x => x∈D)
      (by decide) (by norm_num at *; omega) hp fs (d := d) (t := t) (by
        intro x hx hh
        rw [if_neg carry] at hh
        exact hc x (dom d t x hd hx hh))
    simpa only [Goal,e] using endp

theorem mixed1267_all_leading7_h2 (n : Nat) (hn : 7000000000≤n)
    (hu : n<8000000000) (hs : ∀ x<10, pad 10 n x → x∈([1,2,6,7] : List Nat)) :
    ∀ d<9, ∀ t : Bool, (t=false ∨ ¬pad 10 n 9) → Goal n d t := by
  intro d hd t ht
  have p4 := List.all_eq_true.mp all4 _ (split n 4 (by decide) hs)
  have a4 : (y4.any (pass 4 1 1 (n%10^4) D)) = true ∨ n%10^4∈bad4 := by
    simpa only [ok4,Bool.or_eq_true,List.contains_iff_mem] using p4
  rcases a4 with h4|h4
  · exact win hu (by decide) hs h4
  have p5 := List.all_eq_true.mp all5 _ (lift n 4 bad4 (by decide) hs h4)
  have a5 : (y5.any (pass 5 1 1 (n%10^5) D)) = true ∨ n%10^5∈bad5 := by
    simpa only [ok5,Bool.or_eq_true,List.contains_iff_mem] using p5
  rcases a5 with h5|h5
  · exact win hu (by decide) hs h5
  have p6 := List.all_eq_true.mp all6 _ (lift n 5 bad5 (by decide) hs h5)
  have a6 : (y6.any (pass 6 1 1 (n%10^6) D)) = true ∨ n%10^6∈bad6 := by
    simpa only [ok6,Bool.or_eq_true,List.contains_iff_mem] using p6
  rcases a6 with h6|h6
  · exact win hu (by decide) hs h6
  exact finish n d t hn hu hd hs h6 ht
#print axioms mixed1267_all_leading7_h2
end OMA.R_oeis_a292569_R1_H2_R1.LocalColumns.Mixed1267All

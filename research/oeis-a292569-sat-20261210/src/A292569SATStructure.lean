import A292569SATSemantic
import Mathlib.Data.List.Nodup
namespace A292569SATStructure
open A292569SATSemantic

structure Entry where
  M : Nat
  carry : Bool
  r0 : List Nat
  r1 : List Nat
  deriving DecidableEq

def panel : List Entry := [
  ⟨6534817902,true,[9],[]⟩,⟨3721064958,true,[4],[4]⟩,⟨2371064958,true,[4],[4]⟩,
  ⟨1237064958,true,[4],[4]⟩,⟨7213064958,true,[4],[4]⟩]
def letters : List Nat := [0,2,4,6,7,9]
def inputs : CNF := (List.range 4).flatMap fun i => onehot (letters.map (Atom.input i))
def md (e : Entry) (j : Nat) : Nat := (e.M / 10^(6+j))%10
def branchDigits (e : Entry) : List Nat := (e.r0 ++ e.r1).eraseDups
def body (w : Nat) (e : Entry) : CNF :=
  ((List.range 4).flatMap fun j => onehot ((List.range 10).map (Atom.out w j))) ++
  ((List.range 4).flatMap fun j => letters.flatMap fun a =>
    if j=0 then transitionFirst w a (md e j) e.carry else
    transition w j a (md e j) false ++ transition w j a (md e j) true) ++
  (branchDigits e).flatMap (missing 4 w) ++ failures 4 w e.r0 e.r1

def form (n : Nat) : CNF :=
  inputs ++ (List.range n).flatMap fun w => body w (panel[w]?.getD ⟨0,false,[],[]⟩)

def schema (n : Nat) : Array Atom :=
 ((List.range 4 |>.flatMap fun i => letters.map (Atom.input i)) ++
 (List.range n |>.flatMap fun w =>
   ((List.range 4).flatMap fun i => (List.range 10).map (Atom.out w i)) ++
   ((List.range 4).map fun i => Atom.carry w (i+1)) ++
   (branchDigits (panel[w]?.getD ⟨0,false,[],[]⟩)).map (Atom.missing w))).toArray

theorem sat_inputs (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (hx : ∀ i < 4, x i ∈ letters) : Sat (valuation 4 x o c) inputs := by
  intro C hC
  obtain ⟨i,hi,hC⟩ := List.mem_flatMap.mp hC
  have nd : (letters.map (Atom.input i)).Nodup := List.Nodup.map
    (by intro a b e; injection e) (by decide)
  apply sat_onehot _ _ nd _ _ C hC
  · exact ⟨Atom.input i (x i),List.mem_map.mpr ⟨x i,hx i (List.mem_range.mp hi),rfl⟩,by simp [valuation]⟩
  · intro y hy z hz hy' hz'
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
    simp [valuation] at hy' hz'
    simp [← hy',← hz']

theorem sat_body (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (w : Nat) (e : Entry)
    (hx : ∀ i < 4, x i < 10)
    (hc : ∀ i ≤ 4, c w i ≤ 1)
    (hi : c w 0=e.carry.toNat)
    (ho : ∀ i < 4, o w i = (x i+md e i+c w i)%10)
    (hh : ∀ i < 4, c w (i+1) = (x i+md e i+c w i)/10)
    (hf : ∃ d ∈ (if c w 4=0 then e.r0 else e.r1), ∀ i < 4, o w i ≠ d) :
    Sat (valuation 4 x o c) (body w e) := by
  intro C hC
  simp only [body,List.mem_append] at hC
  rcases hC with ((hC | hC) | hC) | hC
  · obtain ⟨i,him,hC⟩ := List.mem_flatMap.mp hC
    have hij := List.mem_range.mp him
    have nd : ((List.range 10).map (Atom.out w i)).Nodup := List.Nodup.map
      (by intro a b ee; injection ee) List.nodup_range
    apply sat_onehot _ _ nd _ _ C hC
    · have hd : o w i < 10 := by rw [ho i hij]; omega
      exact ⟨Atom.out w i (o w i),List.mem_map.mpr ⟨o w i,List.mem_range.mpr hd,rfl⟩,by simp [valuation]⟩
    · intro y hy z hz hy' hz'
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hz
      simp [valuation] at hy' hz'
      simp [← hy',← hz']
  · obtain ⟨i,him,hC⟩ := List.mem_flatMap.mp hC
    obtain ⟨a,ha,hC⟩ := List.mem_flatMap.mp hC
    have hij := List.mem_range.mp him
    have hb : md e i < 10 := by unfold md; omega
    by_cases hz : i=0
    · subst i
      simp only [if_pos rfl] at hC
      exact sat_transitionFirst 4 x o c w a (md e 0) e.carry hi (ho 0 hij) (hh 0 hij) (hx 0 hij) hb C hC
    · rw [if_neg hz] at hC
      rcases List.mem_append.mp hC with hp | hp
      · exact sat_transition 4 x o c w i a _ false (hc i (by omega)) (ho i hij) (hh i hij) (hx i hij) hb C hp
      · exact sat_transition 4 x o c w i a _ true (hc i (by omega)) (ho i hij) (hh i hij) (hx i hij) hb C hp
  · obtain ⟨d,_,hC⟩ := List.mem_flatMap.mp hC
    exact sat_missing 4 x o c w d C hC
  · exact sat_failures 4 x o c w e.r0 e.r1 (hc 4 (by omega)) hf C hC

theorem sat_form (n : Nat) (x : Nat → Nat) (o c : Nat → Nat → Nat)
    (hx : ∀ i < 4, x i ∈ letters)
    (hw : ∀ w < n, Sat (valuation 4 x o c) (body w (panel[w]?.getD ⟨0,false,[],[]⟩))) :
    Sat (valuation 4 x o c) (form n) := by
  intro C hC
  rcases List.mem_append.mp hC with hp | hp
  · exact sat_inputs x o c hx C hp
  · obtain ⟨w,hm,hh⟩ := List.mem_flatMap.mp hp
    exact hw w (List.mem_range.mp hm) C hh

#print axioms sat_form
end A292569SATStructure

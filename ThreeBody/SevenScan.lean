module

public import ThreeBody.SevenGrid

/-! # Conditional completeness of an endpoint scan, without specifying a polynomial response -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven.Plan

/-- The point query returns estimates for the clock and distance at
each probe in this cell. The estimates need not be polynomials. -/
structure Target (n : ℕ) (D : Distances) (τ : ℝ → ℝ) (i : Fin 7) where
  j : Index
  p : ℝ → ℝ × ℝ
  g : ℝ → ℝ
  k : ℝ → ℝ
  m : ℝ
  time : ℝ → ℝ
  gap : ℝ → ℝ
  test : Cell n p (separation D τ i) g k (lo j) (hi j) m
  ht : ∀ s ∈ Icc (lo j) (hi j), Reading n τ (lo j) (hi j) s (time s)
  hd : ∀ s ∈ Icc (lo j) (hi j), Reading n (separation D τ i) (lo j) (hi j) s (gap s)

/-- For any pair and cell, accept p j records the decision made at the
two endpoints. A proof must validate all accepted signs and certify
exclusions away from the selected intervals for every allowed pair. -/
structure Scan (n : ℕ) (D : Distances) (τ : ℝ → ℝ) (accept : Pair → Index → Prop) where
  clock : Clock τ 72
  target : ∀ i : Fin 7, Target n D τ i
  order : StrictMono (fun i => (target i).j)
  found : ∀ i, accept (data i).pair (target i).j
  sound : ∀ p j, accept p j → Crossing D τ p j
  screen : ∀ p, allowed p → ∀ s ∈ Ioo 0 72, τ s ∈ Ioo 0 12 → D p (τ s) < 3/5 →
    Excluded (D p ∘ τ) s ∨
      ∃ i, (data i).pair = p ∧ s ∈ Ioo (lo (target i).j) (hi (target i).j)

variable {D : Distances} {τ : ℝ → ℝ} {accept : Pair → Index → Prop} {n : ℕ} {i : Fin 7}

def Target.run (A : Target n D τ i) := narrow A.p (steps n) (lo A.j) (hi A.j)

namespace Scan
variable (S : Scan n D τ accept)

/-- With the screening conditions there are no extra accepted
cell/pair combinations, even if several radial rates were inspected. -/
theorem accepted (p : Pair) (j : Index) :
    accept p j ↔ ∃ i, (data i).pair = p ∧ (S.target i).j = j := by
  constructor
  · intro h
    obtain ⟨s,hs,hp,ht,hd,hm⟩ := (S.sound p j h).event S.clock
    rcases S.screen p hp s (within hs) ht hd with he|⟨u,hu,hw⟩
    · exact False.elim (he.no_minimum ((S.clock.local_min (within hs)).mpr hm))
    exact ⟨u,hu,disjoint hw hs⟩
  rintro ⟨u,rfl,rfl⟩
  exact S.found u

include S in
theorem accepted_count : {w : Pair × Index | accept w.1 w.2}.ncard = 7 := by
  let f := fun i => ((data i).pair,(S.target i).j)
  have hi : Function.Injective f := fun _ _ h => S.order.injective (congrArg Prod.snd h)
  have hh : {w : Pair × Index | accept w.1 w.2} = range f := by
    ext ⟨p,j⟩
    change accept p j ↔ ∃ i, ((data i).pair,(S.target i).j) = (p,j)
    simpa only [Prod.mk.injEq] using S.accepted p j
  rw [hh,ncard_range_of_injective hi,Nat.card_fin]

theorem work :
    865 + ∑ i, (S.target i).run.2 ≤ probes n := by
  apply probe_count
  intro i
  obtain ⟨s,⟨hs,hm⟩,_⟩ := (S.target i).test.bracket.one_minimum
  exact ((S.target i).test.refine hs hm).2.1

/-- Every actual minimum is located. The times are in order and both
measurements are accurate at the same minimum. There is no assumed
table of exact event times, distances, or responses to the inputs. -/
theorem complete :
    ∃ t : Fin 7 → ℝ, StrictMono t ∧
      Events D = range (fun i => ((data i).pair,t i)) ∧
      ∀ i, let A := S.target i
           |t i-A.time A.run.1| < tolerance n/2 ∧
           |D (data i).pair (t i)-A.gap A.run.1| < tolerance n/2 := by
  choose s hs hu using fun i => (S.target i).test.bracket.one_minimum
  let t := fun i => τ (s i)
  have inside (i) := within (hs i).1
  have ht (i) : ((data i).pair,t i) ∈ Events D := by
    obtain ⟨w,hw,he⟩ := (S.sound _ _ (S.found i)).event S.clock
    have hw' := hu i w ⟨hw,(S.clock.local_min (within hw)).mpr he.2.2.2⟩
    rw [hw'] at he
    exact he
  have ho : StrictMono t := by
    intro i j hij
    exact S.clock.strict (Ioo_subset_Icc_self (inside i)) (Ioo_subset_Icc_self (inside j))
      (((hs i).1.2.trans_le (ordered (S.order hij))).trans (hs j).1.1)
  refine ⟨t,ho,?_,?_⟩
  · ext ⟨p,u⟩
    constructor
    · rintro ⟨hp,ht',hd,hm⟩
      obtain ⟨w,hw,he⟩ := S.clock.reaches ht'
      change τ w = u at he
      subst u
      have hf := (S.clock.local_min hw).mpr hm
      rcases S.screen p hp w hw ht' hd with he|⟨i,rfl,hi⟩
      · exact False.elim (he.no_minimum hf)
      exact ⟨i,by rw [hu i w ⟨hi,hf⟩]⟩
    rintro ⟨i,hi⟩
    exact hi ▸ ht i
  intro i
  let A := S.target i
  obtain ⟨hz,_,hw⟩ := A.test.refine (hs i).1 (hs i).2
  have hh := Ioo_subset_Icc_self (hs i).1
  exact ⟨(A.ht _ hz).accuracy hz hh hw,(A.hd _ hz).accuracy hz hh hw⟩

include S in
theorem seven : (Events D).ncard = 7 := by
  obtain ⟨t,ho,he,_⟩ := S.complete
  have hh : Function.Injective (fun i => ((data i).pair,t i)) :=
    fun _ _ h => ho.injective (congrArg Prod.snd h)
  rw [he,ncard_range_of_injective hh,Nat.card_fin]

end Scan
end Seven.Plan

end ThreeBody

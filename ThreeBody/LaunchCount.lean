module

public import ThreeBody.LobeCount
public import ThreeBody.Equilateral

/-! # The physical velocity count, conditional on a first-return parametrization

The direct contribution is proved from the Newtonian launch theorem.
The correspondence for the remaining velocities is a separate hypothesis.
No count, maximizer, critical energy or uniqueness of a critical energy
is assumed in that correspondence.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Lobe
open Sundman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def launches (M : Masses) (Q : Bodies E) (b : E) (e : ℝ) :=
  {V | M.center V = b ∧ M.energyOf Q V = e ∧ EventuallyCollides M Q V}

def direct (M : Masses) (Q : Bodies E) (b : E) (V : Bodies E) :=
  ∃ T, Collapse M Q b T V

/-- The time variable in the chart parametrizes the indirect branch.
In particular, completeness has to rule out other histories including
intervening binaries. Injectivity compares *velocities*, not pairs
of velocities and arrival times. -/
structure Correspondence (M : Masses) (Q : Bodies E) (b : E)
    (S : ℝ → ℝ → ℝ) (y r : ℝ) (lift : ℝ → ℝ → Bodies E) : Prop where
  sound : ∀ e, 0 ≤ e → ∀ t ∈ times S y r e,
    lift e t ∈ launches M Q b e ∧ ¬ direct M Q b (lift e t)
  complete : ∀ e, 0 ≤ e → ∀ V ∈ launches M Q b e, ¬ direct M Q b V →
    ∃ t ∈ times S y r e, lift e t = V
  unique : ∀ e, 0 ≤ e → InjOn (lift e) (times S y r e)

variable {M : Masses} {Q : Bodies E} {b : E} {S : ℝ → ℝ → ℝ} {lift : ℝ → ℝ → Bodies E}
variable {y r e floor c : ℝ}

variable [ProperSpace E]

theorem one_direct (M : Masses) (hq : triangle Q) (b : E) (he : 0 ≤ e) :
    ∃! V, V ∈ launches M Q b e ∧ direct M Q b V := by
  obtain ⟨⟨t,v⟩,⟨hv,fee⟩,uq⟩ := physical_energy M hq b he
  change Collapse M Q b t v at hv
  refine ⟨v, ⟨⟨hv.1,fee,of_direct hv⟩, t,hv⟩, ?_⟩
  rintro u ⟨hu,s,hs⟩
  exact congrArg Prod.snd (uq (s,u) ⟨hs,hu.2.1⟩)

namespace Correspondence
variable (C : Correspondence M Q b S y r lift)
include C

theorem add_one (hq : triangle Q) (he : 0 ≤ e) (fin : (times S y r e).Finite) :
    (launches M Q b e).Finite ∧ (launches M Q b e).ncard = (times S y r e).ncard + 1 := by
  obtain ⟨v,⟨hv,hd⟩,u⟩ := one_direct M hq b he
  have nv : v ∉ lift e '' times S y r e := by
    rintro ⟨t,ht,rfl⟩
    exact (C.sound e he t ht).2 hd
  have eq : launches M Q b e = insert v (lift e '' times S y r e) := by
    ext z
    rw [mem_insert_iff]
    constructor
    · intro hz
      by_cases h : direct M Q b z
      · exact Or.inl (u z ⟨hz,h⟩)
      exact Or.inr (C.complete e he z hz h)
    rintro (rfl|⟨t,ht,rfl⟩)
    · exact hv
    exact (C.sound e he t ht).1
  rw [eq,ncard_insert_of_notMem nv (fin.image _),(C.unique e he).ncard_image]
  exact ⟨(fin.image _).insert v,rfl⟩

theorem at_transition (hq : triangle Q) (H : Bounds S floor) (hf : floor ≤ y)
    (hr : 0 < r) (hc : c*r ∈ band) (hh : H.top (c*r) = y) (he : 0 ≤ e) :
    (launches M Q b e).Finite ∧ (launches M Q b e).ncard = total e c := by
  obtain ⟨fin,hc'⟩ := H.counts hf hr hc hh he
  obtain ⟨vf,vh⟩ := C.add_one hq he fin
  exact ⟨vf,vh.trans (by rw [hc',add_direct])⟩

/-- A unique positive critical energy. The cardinalities at and on both
sides of the critical energy are simultaneous conclusions. -/
theorem diagram (hq : triangle Q) (H : Bounds S floor) (hf : floor ≤ y)
    (hr : 0 < r) (hy : y < H.top 0) (small : H.top 0 - floor < 18/100000) :
    ∃! c, 0 < c ∧ ∀ e, 0 ≤ e →
      (launches M Q b e).Finite ∧ (launches M Q b e).ncard = total e c := by
  obtain ⟨c,⟨pc,cc,ht⟩,_⟩ := H.critical small hf hy hr
  have all := fun e (he : 0 ≤ e) =>
    C.at_transition hq H hf hr ⟨(mul_pos pc hr).le,cc.le⟩ ht he
  refine ⟨c, ⟨pc,all⟩, ?_⟩
  rintro z ⟨pz,hz⟩
  apply total_two.mp
  exact (all z pz.le).2.symm.trans ((hz z pz.le).2.trans (total_two.mpr rfl))

/-- Above the parabolic turning height there is no second contribution. -/
theorem above (hq : triangle Q) (H : Bounds S floor)
    (hr : 0 < r) (hy : H.top 0 < y) (he : 0 ≤ e) :
    ∃! V, V ∈ launches M Q b e := by
  have empty : times S y r e = ∅ := by
    by_cases hk : e*r ∈ band
    · rw [times_eq hk]
      exact (H.peak hk).none ((H.decreases.antitoneOn base_mem hk
        (mul_nonneg he hr.le)).trans_lt hy)
    exact times_empty hk
  obtain ⟨v,hv,u⟩ := one_direct M hq b he
  refine ⟨v,hv.1,fun z hz => u z ⟨hz,?_⟩⟩
  by_contra h
  obtain ⟨t,ht,_⟩ := C.complete e he z hz h
  rw [empty] at ht
  exact ht.elim

end Correspondence
end ThreeBody.Lobe

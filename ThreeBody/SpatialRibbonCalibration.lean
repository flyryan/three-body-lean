module

public import ThreeBody.SpatialRibbonResult
public import ThreeBody.SpaceNewtonSecForward

/-! # Connecting the variation test to the fourteen physical measurements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

lemma calibrated (hm : 0 < m) :
    Sec.Calibrated (units m) (targets m) (count m) := by
  intro i x
  simp only [selected,at_index,target,pickOutput]
  split <;> exact scaled_eq hm _ _

/-- The ordered list obtained by the program gives the same physical
measurements as any description using the seven true closest approaches. -/
theorem same_readings (hm : 0 < m) (hx : |x| ≤ 1)
    {σ : Fin (targets m).length → ℝ} {τ : Fin 7 → ℝ}
    (h : Listing (units m) F x 0 12 (targets m) σ) (ht : Record F x τ) :
    Sec.readings (targets m) (count m) F σ = measure F τ := by
  let u := fun i : Fin 7 => σ (i.cast (count m).symm)
  have hv : ∀ i, (target m i).Meets (units m) F x (u i) := by
    intro i
    rw [← at_index]
    exact h.correct _
  have he : Seven.Within x u (Nominal.readings F u) := fun i => row_spec hm i (hv i)
  have hs := (Seven.table hx he).2.1
  have hu : u = τ := by
    apply hs.eq_of_range_eq ht.ordered
    rw [ht.range_eq]
    ext t
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,Ioo_subset_Icc_self ((Seven.table hx he).1 i).1,(hv i).visit⟩
    rintro ⟨i,hi,hw⟩
    obtain ⟨j,_,hj⟩ := h.complete t hi i hw
    exact ⟨j.cast (count m),hj⟩
  rw [←hu]
  funext i
  simp only [Sec.readings,selected,at_index,target,output,measure,Recover.reading,Nominal.readings,u]

end ThreeBody.Space.Newton.Ribbon.SevenRun

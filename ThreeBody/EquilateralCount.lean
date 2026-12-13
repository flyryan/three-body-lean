module

public import ThreeBody.EquilateralOnly
public import Mathlib.Data.Set.Card

/-! # Complete direct count at every energy for an equilateral start -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody
open Sundman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V W : Bodies E} {z : E} {S T e : ℝ}

/-- The product of duration and inward dilation decreases strictly,
including when both launches initially expand. -/
theorem Collapse.product_order (H : Collapse M Q z T V) (G : Collapse M Q z S W)
    (hs : S < T) : T*M.inward Q V < S*M.inward Q W := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,A,hx,hy,hv⟩ := H.project h
  obtain ⟨R,B,hx',hy',hw⟩ := G.project h
  rw [M.inward_eq h,M.inward_eq h,hv,hw,(launch_values (D := F.frame) hx hy).2,
    (launch_values (D := F.frame) hx' hy').2]
  obtain ⟨u,hu,hT⟩ := longer_root hs G.due
  have hf := (A.compare_scale B hu hT (hx'.trans hx.symm) (hy'.trans hy.symm)).1
  have hg : u^3*P.radial T < R.radial S := by
    apply lt_of_mul_lt_mul_left _ (one_pos.trans hu).le
    linarith only [hf]
  calc
    T*P.radial T = S*(u^3*P.radial T) := by rw [hT]; ring
    _ < _ := mul_lt_mul_of_pos_left hg G.due

namespace Sundman
variable [ProperSpace E] (M : Masses) (hq : triangle Q) (heq : Uniform.equilateral Q)
include hq heq

/-- The minimizing launch has no relative velocity. -/
theorem equilateral_rest (b : E) :
    ∃! p : ℝ × Bodies E, Collapse M Q b p.1 p.2 ∧ M.energyOf Q p.2 = -M.binding Q := by
  let x : Placement E := ⟨Q,hq⟩
  obtain ⟨T,V,H,h⟩ := (Placement.range_iff M x b _).mpr
    (Placement.equilateral_floor M x heq).le
  change Collapse M Q b T V at H
  change M.energyOf Q V = -M.binding Q at h
  refine ⟨(T,V),⟨H,h⟩,?_⟩
  rintro ⟨S,U⟩ ⟨G,hg⟩
  change Collapse M Q b S U at G
  change M.energyOf Q U = -M.binding Q at hg
  unfold Masses.energyOf at h hg
  have hu : Radial Q U 0 := Radial.of_rest (show M.spread U ≤ 0 by linarith only [hg])
  have hv : Radial Q V 0 := Radial.of_rest (show M.spread V ≤ 0 by linarith only [h])
  have hh := hu.unique hv (G.1.trans H.1.symm)
  subst U
  exact Prod.ext (G.time_unique H) rfl

/-- Exactly two direct launches at every intermediate negative energy,
with signs and time order relative to the launch from rest. -/
theorem equilateral_pair (b : E) (he : e ∈ Ioo (-M.binding Q) 0) :
    ∃ (s t u : ℝ) (V Z W : Bodies E),
      0 < s ∧ s < t ∧ t < u ∧ V ≠ W ∧
      0 < M.inward Q V ∧ Radial Q Z 0 ∧ M.inward Q W < 0 ∧
      Collapse M Q b t Z ∧
      ∀ a U, (Collapse M Q b a U ∧ M.energyOf Q U = e) ↔
        (a = s ∧ U = V) ∨ (a = u ∧ U = W) := by
  let x : Placement E := ⟨Q,hq⟩
  have hm := Placement.equilateral_floor M x heq
  obtain ⟨s,u,V,W,hs,hu,hne,A,B,ha,hb⟩ :=
    Placement.two_launches M x b (show e ∈ Ioo (Placement.leastEnergy M x) 0 by rw [hm]; exact he)
  let t := Placement.minimizer M x
  obtain ⟨Z,C,_⟩ := physical_time M hq b (Placement.minimizes M x).1
  have hc : M.energyOf Q Z = -M.binding Q := (Placement.at_time M (x := x) C).symm.trans hm
  unfold Masses.energyOf at hc
  have hz : Radial Q Z 0 := Radial.of_rest (show M.spread Z ≤ 0 by linarith only [hc])
  have hv := C.product_order A hs
  have hw := B.product_order C hu
  change t*M.inward Q Z < s*M.inward Q V at hv
  change u*M.inward Q W < t*M.inward Q Z at hw
  rw [hz.inward,zero_mul,mul_zero] at hv hw
  refine ⟨s,t,u,V,Z,W,A.due,hs,hu,hne,pos_of_mul_pos_right hv A.due.le,hz,
    neg_of_mul_neg_right hw B.due.le,C,?_⟩
  intro a U
  constructor
  · rintro ⟨G,hg⟩
    rcases (G.radial_of_equilateral hq heq).two (A.radial_of_equilateral hq heq)
      (B.radial_of_equilateral hq heq) (Placement.size_pos M x)
      (G.1.trans A.1.symm) (G.1.trans B.1.symm) (hg.trans ha.symm) (hg.trans hb.symm) hne with h|h
    · subst U
      exact Or.inl ⟨G.time_unique A,rfl⟩
    subst U
    exact Or.inr ⟨G.time_unique B,rfl⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ⟨A,ha⟩
  exact ⟨B,hb⟩

end Sundman
end ThreeBody

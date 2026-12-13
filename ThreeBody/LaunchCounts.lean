module

public import ThreeBody.EquilateralTime
public import ThreeBody.StrictSize
public import ThreeBody.TwoNegative
public import ThreeBody.CurvatureRange

/-! # Exact counts as finite sets of physical time and velocity pairs -/
@[expose] public section
noncomputable section
open Set Real
namespace ThreeBody
open Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (M : Masses) {Q : Bodies E} (b : E)

def arrivals (Q : Bodies E) (e : ℝ) : Set (ℝ × Bodies E) :=
  {p | Collapse M Q b p.1 p.2 ∧ M.energyOf Q p.2 = e}

lemma one_arrival {A : Type*} (P : A → Prop) (h : ∃! x, P x) :
    {x | P x}.Finite ∧ {x | P x}.ncard = 1 := by
  obtain ⟨a,ha,hu⟩ := h
  have he : {x | P x} = {a} := by
    ext x
    exact ⟨hu x,fun h => (show x = a from h).symm ▸ ha⟩
  rw [he]
  exact ⟨finite_singleton _,ncard_singleton _⟩

omit [ProperSpace E] in
lemma two_arrivals {e s t : ℝ} {V W : Bodies E} (h : V ≠ W)
    (hp : ∀ a U, (Collapse M Q b a U ∧ M.energyOf Q U = e) ↔
      (a = s ∧ U = V) ∨ (a = t ∧ U = W)) :
    (arrivals M b Q e).Finite ∧ (arrivals M b Q e).ncard = 2 := by
  have he : arrivals M b Q e = {(s,V),(t,W)} := by
    ext ⟨a,U⟩
    simp only [arrivals,mem_ofPred_eq,hp,mem_insert_iff,mem_singleton_iff,Prod.mk.injEq]
  have hn : (s,V) ≠ (t,W) := fun hh => h (congrArg Prod.snd hh)
  rw [he]
  exact ⟨(finite_singleton _).insert _,ncard_pair hn⟩

/-- Cards alone cannot distinguish the empty set from an infinite one.
The finiteness assertion here is part of the theorem. -/
theorem equilateral_diagram (hq : triangle Q) (heq : Uniform.equilateral Q) (e : ℝ) :
    (arrivals M b Q e).Finite ∧ (arrivals M b Q e).ncard =
      if e < -M.binding Q then 0 else if -M.binding Q < e ∧ e < 0 then 2 else 1 := by
  let x : Placement E := ⟨Q,hq⟩
  split_ifs with h k
  · have hu : arrivals M b Q e = ∅ := by
      ext ⟨t,V⟩
      rw [iff_false_intro (notMem_empty _),iff_false]
      rintro ⟨G,hg⟩
      exact h.not_ge ((Placement.equilateral_floor M x heq).symm.trans_le
        ((Placement.range_iff M x b e).mp ⟨t,V,G,hg⟩))
    rw [hu]
    exact ⟨finite_empty,by simp⟩
  · obtain ⟨s,t,u,V,Z,W,_,_,_,hne,_,_,_,_,hp⟩ := equilateral_pair M hq heq b k
    exact two_arrivals M b hne hp
  rcases le_or_gt 0 e with hp|hp
  · exact one_arrival _ (physical_energy M hq b hp)
  have hh := le_antisymm (not_lt.mp fun hn => k ⟨hn,hp⟩) (not_lt.mp h)
  rw [hh]
  exact one_arrival _ (equilateral_rest M hq heq b)

namespace Trace

omit [ProperSpace E] in
theorem curvature_set (Q : Bodies E) (r : ℝ) :
    {z | observed curvature M Q b r z} = arrivals M b Q ((r-2*M.binding Q)/4) :=
  Set.ext fun _ => curvature_iff

theorem exact_two (hq : triangle Q) {r : ℝ} (hr : r < 2*M.binding Q)
    (hi : (2*M.binding Q-r)/4*√(M.spread Q) ≤ Arc.ratio*kappa M) :
    {z | observed curvature M Q b r z}.Finite ∧
    {z | observed curvature M Q b r z}.ncard = 2 := by
  rw [curvature_set,show (r-2*M.binding Q)/4 = -((2*M.binding Q-r)/4) by ring]
  obtain ⟨s,t,V,W,_,_,_,hne,hp⟩ := exactly_two_negative M hq b
    (div_pos (sub_pos.mpr hr) (by norm_num : (0:ℝ) < 4)) hi
  exact two_arrivals M b hne hp

theorem equilateral_curvature (hq : triangle Q) (heq : Uniform.equilateral Q) (r : ℝ) :
    {z | observed curvature M Q b r z}.Finite ∧
    {z | observed curvature M Q b r z}.ncard =
      if r < -2*M.binding Q then 0 else
      if -2*M.binding Q < r ∧ r < 2*M.binding Q then 2 else 1 := by
  rw [curvature_set]
  have hu := equilateral_diagram M b hq heq ((r-2*M.binding Q)/4)
  rw [hu.2]
  refine ⟨hu.1,?_⟩
  split_ifs <;> first | rfl | (exfalso; grind)

end Trace
end ThreeBody

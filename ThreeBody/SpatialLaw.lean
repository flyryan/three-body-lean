module

public import ThreeBody.SpatialRestart

/-! # Physical conditions for continuing across a collision, stated without lifted coordinates -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- At contact the direction of the approaching edge has one two-sided
limit. The body outside the pair has one ordinary derivative. -/
def Passage (edge third : ℝ → E) (t : ℝ) : Prop :=
  DifferentiableAt ℝ third t ∧ ∃ d, Tendsto (fun s => unitEdge (edge s)) (𝓝[≠] t) (𝓝 d)

/-- Positions and velocities in the center-of-mass frame. At a collision
there is no prescribed value of the velocity function. -/
structure Law (M : Masses) (e : ℝ) (q v : ℝ → Triple3) (t : ℝ) : Prop where
  apart : 0 < M.spread (q t)
  center : M.center (q t) = 0
  cont : ContinuousAt q t
  isolated : ∀ᶠ s in 𝓝[≠] t, Sundman.ordinary (q s)
  regular : Sundman.ordinary (q t) →
    M.center (v t) = 0 ∧ M.energyOf (q t) (v t) = e ∧
    HasDerivAt q (v t) t ∧ HasDerivAt v (M.accel (q t)) t
  first : (q t).1 = (q t).2.1 →
    Passage (fun s => (q s).2.1 - (q s).1) (fun s => (q s).2.2) t
  second : (q t).2.1 = (q t).2.2 →
    Passage (fun s => (q s).2.2 - (q s).2.1) (fun s => (q s).1) t
  last : (q t).2.2 = (q t).1 →
    Passage (fun s => (q s).1 - (q s).2.2) (fun s => (q s).2.1) t

lemma Valid.equal₁ (H : Valid M e p) : (pos M p).1 = (pos M p).2.1 ↔ r₁ p = 0 := by
  rw [←(gap_norms H).1,norm_eq_zero,sub_eq_zero,eq_comm]

lemma Valid.equal₂ (H : Valid M e p) : (pos M p).2.1 = (pos M p).2.2 ↔ r₂ p = 0 := by
  rw [←(gap_norms H).2.1,norm_eq_zero,sub_eq_zero,eq_comm]

lemma Valid.equal₃ (H : Valid M e p) : (pos M p).2.2 = (pos M p).1 ↔ r₃ p = 0 := by
  rw [←(gap_norms H).2.2,norm_eq_zero,sub_eq_zero]

namespace Run
variable (H : Run M e z)
include H

theorem law (ht : t ∈ lifetime M e z) : Law M e (orbit M e z) (speed M e z) t := by
  refine ⟨H.domain_test.mp ht,(H.neutral ht).1,H.orbit_cont ht,H.physical_clear ht,
    fun h => ⟨(H.neutral ht).2,?_,H.acts ht h⟩,?_,?_,?_⟩
  · rw [inside ht] at h ⊢
    exact H.energy h
  · obtain ⟨s,rfl⟩ := ht
    intro h
    rw [H.point,(H.valid s).equal₁] at h
    exact ⟨(H.spectator₁ h).1.differentiableAt,_,H.direction₁ h⟩
  · obtain ⟨s,rfl⟩ := ht
    intro h
    rw [H.point,(H.valid s).equal₂] at h
    exact ⟨(H.spectator₂ h).1.differentiableAt,_,H.direction₂ h⟩
  · obtain ⟨s,rfl⟩ := ht
    intro h
    rw [H.point,(H.valid s).equal₃] at h
    exact ⟨(H.spectator₃ h).1.differentiableAt,_,H.direction₃ h⟩

end Run

lemma Law.phase (G : Law M e f g t) (h : Sundman.ordinary (f t)) :
    HasDerivAt (fun s => (f s,g s)) (Release.field M (f t,g t)) t :=
  ((G.regular h).2.2.1).prodMk (G.regular h).2.2.2

lemma Law.seed (G : Law M e f g t) (h : Sundman.ordinary (f t)) :
    ∃ z, Run M e z ∧ record M e z t t = f t ∧ rates M e z t t = g t := by
  obtain ⟨z,I⟩ := start M (f t) (g t) h
  obtain ⟨H,_,hx,hv⟩ := I
  have hr := G.regular h
  rw [hr.2.1] at H
  rw [centered_id G.center] at hx
  rw [centered_id hr.1] at hv
  rw [←H.starts.1] at hx
  rw [←H.starts.2] at hv
  exact ⟨z,H,by rw [record,sub_self,hx],by rw [rates,sub_self,hv]⟩

end ThreeBody.Space

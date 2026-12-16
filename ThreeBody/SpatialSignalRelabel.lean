module

public import ThreeBody.SpatialCongruenceCount
public import ThreeBody.SpaceFlyoutCoulombImpactWeigh
public import ThreeBody.SpatialSignalImpact

/-! # All compatible mass permutations and scales are attained -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}

/-- A complete inertia reading physically realizable by a specified ordered
triple. The launch is ordinary and the given domain is the maximal one. -/
def Realizable (N : Masses) (D : Set ℝ) (p : ℝ → ℝ) :=
  ∃ Q W g, MaximalFlight N Q W D g ∧ Sundman.ordinary Q ∧ EqOn p (inertiaAt N g) D

lemma realize (H : MaximalFlight M P V D f) (hp : Sundman.ordinary P) :
    Realizable M D (inertiaAt M f) := ⟨P,V,f,H,hp,fun _ _ => rfl⟩

namespace Realizable

theorem cycle (h : Realizable M D p) : Realizable (masses M) D p := by
  obtain ⟨Q,W,g,K,hq,he⟩ := h
  refine ⟨_,_,_,cycle_maximal K,(Ejection.Cycle.ordinary Q).mpr hq,?_⟩
  intro t ht
  rw [he ht,inertiaAt,inertiaAt,Ejection.Cycle.next,Ejection.Cycle.spread]

theorem turn (h : Realizable M D p) : Realizable (Relabel.reverse M) D p := by
  obtain ⟨Q,W,g,K,hq,he⟩ := h
  refine ⟨_,_,_,Transpose.maximal K,(Transpose.ordinary Q).mpr hq,?_⟩
  intro t ht
  rw [he ht,inertiaAt,inertiaAt,Transpose.swap,Transpose.spread]

theorem listed (h : Realizable N D p) (hl : Listed M N) : Realizable M D p := by
  rcases hl with rfl|rfl|rfl
  · exact h
  · exact h.cycle.cycle
  exact h.cycle

theorem scale (h : Realizable M D p) (hs : Scale u M N) : Realizable N D p := by
  obtain ⟨Q,W,g,K,hq,he⟩ := h
  obtain ⟨f,H,_,hf⟩ := hs.readings K hq
  exact ⟨_,_,f,H,(Scale.regular_iff hs.pos _).mpr hq,he.trans hf⟩

end Realizable

lemma gravity (hr : compatible M.G N.G r) : N.G = (Real.sqrt r)⁻¹^5 * M.G := by
  have hp := hr.1
  have hs := Real.sq_sqrt hp.le
  apply (sq_eq_sq₀ N.grav.le (mul_pos (by positivity) M.grav).le).mp
  rw [mul_pow,←hr.2,←pow_mul,show 5*2=2*5 by decide,pow_mul,inv_pow,hs]
  field_simp

lemma scale_step (hr : compatible M.G N.G r)
    (h : N.m₁=r*M.m₁) (k : N.m₂=r*M.m₂) (l : N.m₃=r*M.m₃) :
    Scale (Real.sqrt r)⁻¹ M N := by
  refine ⟨inv_pos.mpr (Real.sqrt_pos.mpr hr.1),?_,?_,?_,gravity hr⟩ <;>
    simp only [h,k,l,inv_pow,Real.sq_sqrt hr.1.le,div_inv_eq_mul,mul_comm]

theorem Realizable.scaled (h : Realizable M D p) (hr : compatible M.G N.G r)
    (hm : ScaleMatch M N r) : Realizable N D p := by
  rcases hm with ⟨ha,⟨hb,hc⟩|⟨hb,hc⟩⟩
  · exact h.scale (scale_step hr ha hb hc)
  exact h.turn.scale (scale_step (M:=Relabel.reverse M) (N:=N) hr ha hb hc)

end ThreeBody.Space.Tidal.LongRange.Impact

module

public import ThreeBody.SpaceFlyoutCoulombMirrors

/-! # Propagation of reflection constraints through any intermediate binary contacts -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Flyout (left right)
variable {j : ℝ → Triple3} {Z : Triple3}
open Isosceles
open Ejection.Frame (send)
variable {A : Triple3 → Triple3} {C : Triple3 → Prop}

structure Reflection (M : Masses) (A : Triple3 → Triple3) (C : Triple3 → Prop) : Prop where
  transform : ∀ ⦃e D f⦄, Flight M e D f → Flight M e D (fun t => A (f t))
  rate : ∀ ⦃f : ℝ → Triple3⦄ ⦃Q t⦄, HasDerivAt f Q t →
    HasDerivAt (fun u => A (f u)) (A Q) t
  fixed : ∀ P, centered M P = centered M (A P) ↔ C P

lemma Reflection.preserve (h : Reflection M A C) (H : Flight M e D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) (hp : C (f t)) (hv : C (deriv f t)) :
    ∀ s ∈ D, C (f s) := by
  have hd := h.rate (((H.laws _ ht).regular ho).2.1.hasDerivAt)
  have hh := relative_identical H (h.transform H) ht ho ((h.fixed (f t)).mpr hp)
    (by rw [hd.deriv];exact (h.fixed _).mpr hv)
  exact fun _ hs => (h.fixed _).mp (hh hs)

lemma Reflection.extend (h : Reflection M A C) (H : Flight M e D f)
    (hd : ∀ᶠ t in atTop, t ∈ D) (hC : ∀ᶠ t in atTop, C (f t)) :
    ∀ t ∈ D, C (f t) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hC
  obtain ⟨s,hs,ht⟩ := (hd.and (eventually_gt_atTop T)).exists
  have he := relative_local H (h.transform H) hs (by
    filter_upwards [lt_mem_nhds ht] with t hu
    exact (h.fixed (f t)).mpr (hT t hu.le))
  exact fun _ hs => (h.fixed _).mp (he hs)

lemma Reflection.tangent (h : Reflection M A C) (H : Flight M e D f)
    (ht : t ∈ D) (ho : Sundman.ordinary (f t)) (hC : ∀ s ∈ D, C (f s)) :
    C (deriv f t) := by
  have hx := ((H.laws _ ht).regular ho).2.1.hasDerivAt
  have h₀ := centered_deriv M hx
  have h₁ := centered_deriv M (h.rate hx)
  apply (h.fixed _).mp
  refine h₀.unique (h₁.congr_of_eventuallyEq ?_)
  filter_upwards [H.isOpen.mem_nhds ht] with s hs
  exact (h.fixed _).mpr (hC s hs)

theorem Reflection.test (h : Reflection M A C) (H : Flight M e D f)
    (hd : ∀ᶠ t in atTop, t ∈ D) (ht : t ∈ D) (ho : Sundman.ordinary (f t)) :
    (∀ᶠ s in atTop, C (f s)) ↔ C (f t) ∧ C (deriv f t) := by
  constructor
  · intro hC
    have he := h.extend H hd hC
    exact ⟨he t ht,h.tangent H ht ho he⟩
  rintro ⟨hp,hv⟩
  exact hd.mono (h.preserve H ht ho hp hv)

end Tidal.LongRange

end ThreeBody.Space

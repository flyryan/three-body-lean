module

public import ThreeBody.SpatialKeplerAxes
public import ThreeBody.SpatialKeplerRotation

/-! # Recovering the frame from its fixed directions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {W₀ : Type} [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀]
  {F G R₁ R₂ : ℝ → W₀} {θ ω ε : ℝ → ℝ} {A₀ B₀ : W₀}

lemma Axes.original (ha : Axes F G θ A₀ B₀) :
    Tracks 2 F (fun t => turn A₀ B₀ (θ t)) ∧
    Tracks 2 G (fun t => side A₀ B₀ (θ t)) := by
  constructor
  · refine (ha.first.error.turn ha.second.error θ).eq ?_
    refine Eventually.of_forall (fun t => ?_)
    conv => rhs; lhs; rw [← turn_inverse (F t) (G t) (θ t)]
    simp only [turn,smul_sub]
    abel
  refine (ha.first.error.side ha.second.error θ).eq ?_
  refine Eventually.of_forall (fun t => ?_)
  conv => rhs; lhs; rw [← side_inverse (F t) (G t) (θ t)]
  simp only [side,smul_sub]
  abel

structure Ellipse where
  first : E
  second : E
  p : ℝ
  q : ℝ
  frame : Frame first second p q
  regular : p^2 + q^2 < 1

variable {F₁ F₂ : ℝ → E} {p q : ℝ → ℝ} {A B : E} {m l : ℝ}

lemma paired_frame (h : ∀ᶠ t in atTop, Frame (F₁ t) (F₂ t) (p t) (q t))
    (hs : Axes F₁ F₂ θ A B) (ht : Axes p q θ m l) : Frame A B m l :=
  Frame.closed (h.mono fun t h => h.turning (-θ t))
    (hs.first.limit (by decide)) (hs.second.limit (by decide))
    (ht.first.limit (by decide)) (ht.second.limit (by decide))

lemma paired_regular (h : Axes p q θ m l)
    (hb : ∃ c : ℝ, c < 1 ∧ ∀ᶠ t in atTop, p t ^2 + q t ^2 ≤ c) : m^2 + l^2 < 1 := by
  obtain ⟨c,hc,he⟩ := hb
  have hu := (h.first.limit (by decide)).pow 2
  have hv := (h.second.limit (by decide)).pow 2
  apply lt_of_le_of_lt (le_of_tendsto (hu.add hv) ?_) hc
  filter_upwards [he] with t ht
  rw [height_preserved]
  exact ht

end Tidal.Scattering

end ThreeBody.Space

module

public import ThreeBody.SpatialWeighedSpeed

/-! # A final square and the exceptional radial case -/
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
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}

open Continuum
variable {r₀ : Prior}

lemma flat (hi : Possible i) (h : spin i=0) : i.y=i.p*i.z := by
  have hv := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hi.size.ne')
  have hh := hi.gram
  rw [hv,mul_zero] at hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))

lemma ext (h : EqualScale i j) (ha : i.a=j.a) (hv : i.V=j.V) (hz : i.z=j.z)
    (hy : i.y=j.y) : i=j := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  cases i
  cases j
  simp only [Data.mk.injEq]
  exact ⟨h₀,h₁,hz,h₂,hy,hv,ha,h₃,h₄,h₅,h₆⟩

namespace Pair
variable (h : Pair r₀ i j)
include h

lemma last (hs : signs r₀ i=signs r₀ j) : i.y=j.y := by
  by_cases hh : r₀.spin=some 0
  · rw [flat h.aValid (h.left.2 _ hh),flat h.bValid (h.right.2 _ hh),
      h.common.radial,h.cosine hs]
  have ha : setY i (5*i.p*i.z)=setY j (5*j.p*j.z) :=
    ext ⟨h.common.size,h.common.cusp,h.common.radial,h.common.gravity,h.common.pull,
      h.common.skew,h.common.mix⟩ (h.signed hs) (h.speed hs) (h.cosine hs)
      (by change 5*i.p*i.z=5*j.p*j.z; rw [h.common.radial,h.cosine hs])
  have h₁₆ : i.c16=j.c16 := h.rows 16 (r₀.basic.2.2.2.2.2 hh)
  have hrate : Prefix.rate i=Prefix.rate j := by
    rw [Prefix.rate,Prefix.rate,h.common.cusp,h.common.pull]
  rw [complete_square i,complete_square j,ha,hrate] at h₁₆
  have hc := mul_left_cancel₀ (Prefix.rate_pos h.bValid).ne' (add_left_cancel h₁₆)
  have he : Sparse.centered i=Sparse.centered j := by
    apply Sparse.sign_test _ hc
    simpa only [signs,hh,ite_false] using congrArg
      (fun b : Bool × Bool × Bool => b.2.2) hs
  rw [Sparse.centered,Sparse.centered,h.common.radial,h.cosine hs] at he
  linarith only [he]

theorem recover (hs : signs r₀ i=signs r₀ j) : i=j :=
  ext h.common (h.signed hs) (h.speed hs) (h.cosine hs) (h.last hs)

end Pair

end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

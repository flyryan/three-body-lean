module

public import ThreeBody.SpatialBeyondBalance

/-! # Angular momentum through repeated inner contacts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Beyond
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt)
open RadialPhase (Linear Repeats profile)
variable {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {x y w d W U A B C : E} {L v l h θ : ℝ}

open Flyout (left right)

lemma angular_rate {u v : ℝ → E} (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v W t) :
    HasDerivAt (fun a => moment (u a) (v a)) (moment (u t) W) t := by
  have dm (i j : Fin 3) :
      HasDerivAt (fun a => u a i*v a j - u a j*v a i)
        (u t i*W j - u t j*W i) t := by
    convert! ((coord_deriv hu i).mul (coord_deriv hv j)).sub
      ((coord_deriv hu j).mul (coord_deriv hv i)) using 1
    ring
  apply vector_rate
  intro i
  fin_cases i
  · exact dm 1 2
  · exact dm 2 0
  exact dm 0 1

/-- Weighted total angular momentum has zero derivative even if B meets C. -/
lemma stationary (H : Flight M e D f) (ht : t ∈ D) (hs : 0 < separation (f t)) :
    HasDerivAt (combined M f) 0 t := by
  have ho := angular_rate (Ejection.spectator_diff (H.laws t ht) hs).hasDerivAt
    (Ejection.spectator_law H ht hs)
  have hi := (BoundedPair.turn_rate H ht hs).const_smul (ratio M)
  exact (exchange M (f t)) ▸ (show HasDerivAt (combined M f)
    (moment (Flyout.offset M (f t)) (Flyout.offset M (M.accel (f t))) +
      ratio M • moment (pair (f t)) (Bounds.field M (f t))) t from ho.add hi)

lemma same_on_tail {g : ℝ → E} (hd : ∀ t ≥ T, HasDerivAt g 0 t) (ht : T ≤ t) :
    g t = g T := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f':=fun _ => (0:E)) (a:=T) (b:=t) (C:=0)
    (fun u hu => (hd u hu.1).hasDerivWithinAt)
    (fun _ _ => (norm_zero).le) t (right_mem_Icc.mpr ht)
  rw [zero_mul] at he
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

theorem conserved (H : Flight M e D f) (h : Outcome D f) :
    ∃ K : E, ∀ᶠ t in atTop, combined M f t = K := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (Average.apart h)
  exact ⟨_,(eventually_ge_atTop T).mono
    fun _ ht => same_on_tail (fun u hu => stationary H (hT u hu).1 (hT u hu).2) ht⟩

end Tidal.Beyond

end ThreeBody.Space

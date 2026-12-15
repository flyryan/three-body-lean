module

public import ThreeBody.SpatialTuneComponents

/-! # A single choice of phase across the whole future -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Tidal.Shooting.Slow
open Burrau
open Ejection (separation jacobi)
open BoundedPair (Outcome lengthAt clearance Floor)
open RadialPhase (Leg Frequency Clock lenz pairing instant)
open Tilt (mass initial axis base normal)
variable {D D' : Set ℝ} {Q V P Z : Triple3} {f g : ℝ → Triple3}
  {x y w W U A B C : E} {L v l h θ : ℝ} {p q : ℝ}

namespace Sweep
variable (H : Sweep p k)

lemma preserve {a : ℝ → ℝ} (hd : ∀ t ≥ 0, HasDerivAt a 0 t) (hs : 0 ≤ s) : a s = a 0 := by
  apply le_antisymm
  · have hh := increase (p₀:=fun t => -a t) hs (by
      intro u hu;exact ⟨_,(hd u hu.1).neg,by norm_num⟩)
    exact neg_le_neg_iff.mp hh
  exact increase (p₀:=a) hs (fun _ hu => ⟨_,hd _ hu.1,le_rfl⟩)

lemma direction (hs : 0 ≤ s) : H.cosine s = cos (H.angle s) ∧ H.sine s = -sin (H.angle s) := by
  have ha := preserve (a:=fun t => H.cosine t*cos (H.angle t)-H.sine t*sin (H.angle t)) (by
    intro t ht
    convert! ((H.component_x ht).mul (H.angle_rate ht).cos).sub
      ((H.component_y ht).mul (H.angle_rate ht).sin) using 1
    ring) hs
  have hb := preserve (a:=fun t => H.cosine t*sin (H.angle t)+H.sine t*cos (H.angle t)) (by
    intro t ht
    convert! ((H.component_x ht).mul (H.angle_rate ht).sin).add
      ((H.component_y ht).mul (H.angle_rate ht).cos) using 1
    ring) hs
  have he : H.cosine 0 = 1 ∧ H.sine 0 = 0 := by
    simp [cosine,sine,amplitudeAt,power,H.start.1,H.start.2]
  simp only [he.1,he.2,H.angle_zero,sin_zero,cos_zero,one_mul,zero_mul,sub_zero,add_zero] at ha hb
  constructor
  · linear_combination cos (H.angle s)*ha + sin (H.angle s)*hb -
      H.cosine s * sin_sq_add_cos_sq (H.angle s)
  linear_combination cos (H.angle s)*hb - sin (H.angle s)*ha -
    H.sine s * sin_sq_add_cos_sq (H.angle s)

lemma identity (hs : 0 ≤ s) :
    H.line s = H.amplitudeAt s*cos (H.angle s) ∧
      H.radial s = H.amplitudeAt s*(-sin (H.angle s)) := by
  have ha := H.amp_pos hs
  have ⟨hx,hy⟩ := H.direction hs
  rw [cosine,div_eq_iff ha.ne',mul_comm] at hx
  rw [sine,div_eq_iff ha.ne',mul_comm] at hy
  exact ⟨hx,hy⟩

end Sweep

end Tidal.Shooting.Slow

end ThreeBody.Space

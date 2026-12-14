module

public import ThreeBody.SpatialBurrauMarkBounds

/-! # Angular velocity towards a moving target in the anomaly frame -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

variable {A L : E}

namespace Anomaly
variable {u v : ℝ → E} {N : E}

lemma Mark.speed (h : Mark a b c d) {A' B' D' ω η ζ χ : ℝ}
    (ha : A' = ω*b+η) (hb : B' = -ω*a+ζ) (hd : D' = (a*η+b*ζ-c*χ)/d) :
    (across a b c d * ((A'*c+a*χ)+(B'*d+b*D')) -
      along a b c d * ((B'*c+b*χ)-(A'*d+a*D'))) /
      (2*(along a b c d ^2+across a b c d ^2)) =
      (ω+error a b c d η ζ χ)/2 := by
  have he : across a b c d * ((A'*c+a*χ)+(B'*d+b*D')) -
      along a b c d * ((B'*c+b*χ)-(A'*d+a*D')) =
      (a^2+b^2)*(b*A'-a*B'+c*D'-d*χ) := by
    unfold along across
    linear_combination -(b*A'-a*B')*h.same
  rw [he,h.identity,ha,hb,hd,error]
  have hr := h.radius
  have hh := h.nonzero
  field_simp
  unfold along across
  linear_combination χ*h.same

def gap (j a b c : ℝ) :=
  phaseGap (along a b c (root j a b c)) (across a b c (root j a b c))

lemma gap_rate {F G H : ℝ → ℝ} {ω η ζ χ : ℝ}
    (hj : j = 1 ∨ j = -1) (hh : (1/16:ℝ)^2 ≤ discr (F t) (G t) (H t))
    (hf : HasDerivAt F (ω*G t+η) t) (hg : HasDerivAt G (-ω*F t+ζ) t)
    (hh' : HasDerivAt H χ t) (hn : ¬ (F t = H t ∧ G t = root j (F t) (G t) (H t))) :
    HasDerivAt (fun s => gap j (F s) (G s) (H s))
      ((ω+error (F t) (G t) (H t) (root j (F t) (G t) (H t)) η ζ χ)/2) t := by
  have hm := mark hj hh
  have hb := root_rate hj hh hf hg hh'
  have hz := phase_rate ((hf.mul hh').add (hg.mul hb)) ((hg.mul hh').sub (hf.mul hb))
    hm.positive (fun h => hn (hm.reached h))
  rw [←hm.speed (ω:=ω) (η:=η) (ζ:=ζ) (χ:=χ) rfl rfl rfl]
  exact hz

end Anomaly

end Burrau

end ThreeBody.Space

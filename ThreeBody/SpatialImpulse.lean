module

public import ThreeBody.SpatialVisit

/-! # Forces acting on the body outside each close pair -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def tug (c : ℝ) (u : U) := c • pull (Q u)

lemma tug_bound {u : U} (hc : 0 < c) (hd : 0 < d) (h : d ≤ ‖u‖^2) :
    ‖tug c u‖ ≤ c/d^2 := by
  have hx := hd.trans_le h
  rw [tug,norm_smul,Real.norm_of_nonneg hc.le,pull,norm_smul,Q_norm,
    Real.norm_of_nonneg (by positivity),←mul_one_div]
  apply mul_le_mul_of_nonneg_left _ hc.le
  rw [inv_mul_le_iff₀ (by positivity)]
  field_simp
  nlinarith only [pow_le_pow_left₀ hd.le h 2]

lemma force_rule {x y : ℝ → E} {u v : U} {D : E}
    (hx : HasDerivAt x (k • ((-a*r) • pull (Q u) - D)) t)
    (hy : HasDerivAt y (k • ((-b*r) • pull (Q v) - D)) t) :
    HasDerivAt (fun s => x s - y s) ((k*r) • (tug b v - tug a u)) t := by
  convert! hx.sub hy using 1
  unfold tug
  module

def force₁ (M : Masses) (p : Phase) := tug (c₁ M) p.1.1 - tug (c₃ M) p.1.2.2

lemma Run.mom₁_deriv (H : Run M e z) (h : Clear z t) :
    HasDerivAt (fun s => mom₁ M (z s)) (tick M e (z t) • force₁ M (z t)) t := by
  have hh : HasDerivAt z (β M e (z t) • field M e (z t)) t := (H.full t).2
  simp only [mom₁,momentum₁]
  exact force_rule ((H.valid t).P₃_deriv h hh) ((H.valid t).P₁_deriv h hh)

lemma Valid.clear₁ (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p) (h : r₂ p ≤ d) :
    d ≤ r₃ p ∧ d ≤ r₁ p := by
  have ha := H.far₂ hp (by linarith only [hd,h])
  exact ⟨by linarith only [hd,ha.1],by linarith only [hd,ha.2]⟩

lemma Valid.force₁_bound (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p)
    (h : r₂ p ≤ d) : ‖force₁ M p‖ ≤ c₁ M/d^2 + c₃ M/d^2 := by
  obtain ⟨a₁,a₂,a₃⟩ := strengths M
  obtain ⟨hb,hc⟩ := H.clear₁ hd hp h
  exact (norm_sub_le _ _).trans (add_le_add (tug_bound a₁ hd hc) (tug_bound a₃ hd hb))

def force₂ (M : Masses) (p : Phase) := tug (c₂ M) p.1.2.1 - tug (c₁ M) p.1.1

lemma Run.mom₂_deriv (H : Run M e z) (h : Clear z t) :
    HasDerivAt (fun s => mom₂ M (z s)) (tick M e (z t) • force₂ M (z t)) t := by
  have hh : HasDerivAt z (β M e (z t) • field M e (z t)) t := (H.full t).2
  simp only [mom₂,momentum₂]
  exact force_rule ((H.valid t).P₁_deriv h hh) ((H.valid t).P₂_deriv h hh)

lemma Valid.clear₂ (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p) (h : r₃ p ≤ d) :
    d ≤ r₁ p ∧ d ≤ r₂ p := by
  have ha := H.far₃ hp (by linarith only [hd,h])
  exact ⟨by linarith only [hd,ha.1],by linarith only [hd,ha.2]⟩

lemma Valid.force₂_bound (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p)
    (h : r₃ p ≤ d) : ‖force₂ M p‖ ≤ c₂ M/d^2 + c₁ M/d^2 := by
  obtain ⟨a₁,a₂,a₃⟩ := strengths M
  obtain ⟨hb,hc⟩ := H.clear₂ hd hp h
  exact (norm_sub_le _ _).trans (add_le_add (tug_bound a₂ hd hc) (tug_bound a₁ hd hb))

def force₃ (M : Masses) (p : Phase) := tug (c₃ M) p.1.2.2 - tug (c₂ M) p.1.2.1

lemma Run.mom₃_deriv (H : Run M e z) (h : Clear z t) :
    HasDerivAt (fun s => mom₃ M (z s)) (tick M e (z t) • force₃ M (z t)) t := by
  have hh : HasDerivAt z (β M e (z t) • field M e (z t)) t := (H.full t).2
  simp only [mom₃,momentum₃]
  exact force_rule ((H.valid t).P₂_deriv h hh) ((H.valid t).P₃_deriv h hh)

lemma Valid.clear₃ (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p) (h : r₁ p ≤ d) :
    d ≤ r₂ p ∧ d ≤ r₃ p := by
  have ha := H.far₁ hp (by linarith only [hd,h])
  exact ⟨by linarith only [hd,ha.1],by linarith only [hd,ha.2]⟩

lemma Valid.force₃_bound (H : Valid M e p) (hd : 0 < d) (hp : 8*d ≤ R p)
    (h : r₁ p ≤ d) : ‖force₃ M p‖ ≤ c₃ M/d^2 + c₂ M/d^2 := by
  obtain ⟨a₁,a₂,a₃⟩ := strengths M
  obtain ⟨hb,hc⟩ := H.clear₃ hd hp h
  exact (norm_sub_le _ _).trans (add_le_add (tug_bound a₃ hd hc) (tug_bound a₂ hd hb))

end ThreeBody.Space

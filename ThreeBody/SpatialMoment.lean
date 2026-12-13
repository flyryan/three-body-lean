module

public import ThreeBody.SpatialVariance

/-! # Momentum estimates with the singular factor removed -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma kinetic (M : Masses) (p : Phase) :
    M.spread (vel M p) = M.m₁ * ‖(vel M p).1‖^2 + M.m₂ * ‖(vel M p).2.1‖^2 +
      M.m₃ * ‖(vel M p).2.2‖^2 := by
  simpa only [vel_center,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] using
    M.centered_formula (vel M p)

lemma cap_rule {v : E} {m : ℝ} (hm : 0 < m) (ht : m ≤ M.total)
    (hv : m * ‖v‖^2 ≤ M.spread (vel M p)) (hr : 0 < r)
    (hk : r * M.spread (vel M p) ≤ reserve M e d) :
    r * ‖m • v‖^2 ≤ cap M e d := by
  calc
    _ = m * (r * (m * ‖v‖^2)) := by rw [norm_smul,Real.norm_of_nonneg hm.le]; ring
    _ ≤ M.total * reserve M e d := mul_le_mul ht
      ((mul_le_mul_of_nonneg_left hv hr.le).trans hk) (by positivity) M.total_pos.le

lemma Valid.momenta (H : Valid M e p) (hr : 0 < r) (h : r ≤ d)
    (h₁ : r ≤ r₁ p) (h₂ : r ≤ r₂ p) (h₃ : r ≤ r₃ p) :
    r * ‖mom₁ M p‖^2 ≤ cap M e d ∧ r * ‖mom₂ M p‖^2 ≤ cap M e d ∧
    r * ‖mom₃ M p‖^2 ≤ cap M e d := by
  have a := M.h₁
  have b := M.h₂
  have c := M.h₃
  have hs := H.reserve hr h h₁ h₂ h₃
  have h₁' : 0 ≤ M.m₁ * ‖(vel M p).1‖^2 := by positivity
  have h₂' : 0 ≤ M.m₂ * ‖(vel M p).2.1‖^2 := by positivity
  have h₃' : 0 ≤ M.m₃ * ‖(vel M p).2.2‖^2 := by positivity
  refine ⟨cap_rule a ?_ ?_ hr hs,cap_rule b ?_ ?_ hr hs,cap_rule c ?_ ?_ hr hs⟩
  all_goals first | (unfold Masses.total; linarith only [a,b,c]) |
    (rw [kinetic]; linarith only [h₁',h₂',h₃'])

def Outside (M : Masses) (d b : ℝ) (p : Phase) : Prop :=
  (r₁ p ≤ d → ‖mom₃ M p‖ ≤ b) ∧ (r₂ p ≤ d → ‖mom₁ M p‖ ≤ b) ∧
    (r₃ p ≤ d → ‖mom₂ M p‖ ≤ b)

lemma factor_bound {x y r v A : ℝ}
    (hd : 0 < d) (hx : 0 < x) (hy : 0 < y) (_hr : 0 < r)
    (ha : 0 ≤ A) (hrx : x ≤ a) (hry : y ≤ a)
    (hb : r ≤ d → v ≤ b^2)
    (hv : ∀ l : ℝ, 0 < l → l ≤ d → l ≤ x → l ≤ y → l ≤ r → l*v ≤ A) :
    x*y*v ≤ (b^2 + A/d + A) * a * (1+a) := by
  have h := hx.trans_le hrx
  have h₁ : 0 ≤ A/d := by positivity
  have big (hv' : v ≤ b^2 + A/d + A) :
      x*y*v ≤ (b^2 + A/d + A)*a*(1+a) := by
    rw [mul_comm (x*y),mul_assoc (b^2 + A/d + A)]
    exact mul_le_mul hv' (mul_le_mul hrx (by linarith only [hry]) hy.le h.le)
      (by positivity) (by positivity)
  by_cases hrd : r ≤ d
  · exact big (by linarith only [hb hrd,h₁,ha])
  have ha' : A * a ≤ (b^2 + A/d + A)*a*(1+a) := by
    rw [mul_assoc (b^2 + A/d + A)]
    exact mul_le_mul (by linarith only [sq_nonneg b,h₁]) (by nlinarith only [sq_nonneg a])
      h.le (by positivity)
  rcases le_total d (min x y) with hmin|hmin
  · have hh := hv d hd le_rfl (le_min_iff.mp hmin).1 (le_min_iff.mp hmin).2 (le_of_not_ge hrd)
    have hh' : v ≤ A / d := (le_div_iff₀' hd).mpr hh
    exact big (by linarith only [hh',sq_nonneg b,ha])
  have hh := hv _ (lt_min hx hy) hmin (min_le_left _ _) (min_le_right _ _)
    (hmin.trans (le_of_not_ge hrd))
  apply le_trans _ ha'
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy] at hh
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hy.le |>.trans (mul_le_mul_of_nonneg_left hry ha)
  rw [min_eq_right hxy] at hh
  rw [mul_comm x y,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hh hx.le |>.trans (mul_le_mul_of_nonneg_left hrx ha)

end ThreeBody.Space

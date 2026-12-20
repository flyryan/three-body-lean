import FastTurnPair

/-! Analytic paths following the limiting ellipse and translating two dates simultaneously. -/
namespace Three.FastTurn
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {a b c d P : ℝ} {K : E → E}

namespace Lap
variable (l : Lap O K x)

def ride (c t u s : ℝ) : Twin E :=
  ((0,l.point s),t + l.shift c s,u + l.shift c s)

theorem start_ride (c t u : ℝ) :
    l.ride c t u 0 = ((0,x),t,u) := by
  simp [ride,l.start,l.begin_at]

theorem end_ride (c t u : ℝ) :
    l.ride c t u l.period =
      ((0,x),t + l.shift c l.period,u + l.shift c l.period) := by
  simp [ride,l.finish]

theorem analytic_ride (c t u s : ℝ) : AnalyticAt ℝ (l.ride c t u) s :=
  (analyticAt_const.prod (l.path s (mem_univ _))).prod
    ((analyticAt_const.add (l.analytic c s)).prod (analyticAt_const.add (l.analytic c s)))

theorem run_ride (j : c ≠ 0) (t u s : ℝ) :
    HasDerivAt (l.ride c t u) ((deriv l.date s / c) • released c K (l.point s)) s := by
  have a := ((hasDerivAt_const s (0:ℝ)).prodMk (l.run s)).prodMk
    (((l.deriv_shift c s).const_add t).prodMk ((l.deriv_shift c s).const_add u))
  have h : (deriv l.date s / c) • released c K (l.point s) =
      ((0,deriv l.date s • K (l.point s)),deriv l.date s / c,deriv l.date s / c) := by
    simp only [released,Prod.smul_mk,mul_zero,smul_smul,div_mul_cancel₀ _ j,
      smul_eq_mul,mul_one]
  rw [h]
  exact a

end Lap

theorem along {F G : Twin E → ℝ} {γ : ℝ → Twin E} {d : ℝ} {w : Twin E}
    (A : AnalyticAt ℝ F (γ t)) (B : AnalyticAt ℝ G (γ t))
    (p : HasDerivAt γ (d • w) t) (q : bracket F G (γ t) w = 0) :
    Still (F ∘ γ) (G ∘ γ) t := by
  refine ⟨_,_,A.differentiableAt.hasFDerivAt.comp_hasDerivAt t p,
    B.differentiableAt.hasFDerivAt.comp_hasDerivAt t p,?_⟩
  simp only [Function.comp_apply,map_smul,smul_eq_mul]
  unfold bracket at q
  linear_combination d * q

end
end Three.FastTurn

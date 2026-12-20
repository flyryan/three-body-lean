import PoleJacobiRates
import PoleJacobiCorrect

/-! A corrected physical solution in the auxiliary chart. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable {p : Site} {w : Space}

namespace Passage
variable (c : Passage p w)


def aux (t : ℝ) := fix (c.axis t) (c.ray t) (trial p w t)
def path (t : ℝ) : Space := (scale p w t,c.x t,c.v t,c.aux t)

lemma fit : c.ray 0 = c.axis 0 ×₃ trial p w 0 := by
  rw [c.base,c.zeroth,trial,zero_smul,add_zero];rfl

theorem home : c.path 0 = w := by
  have h : c.aux 0 = w.2.2.2 := by rw [aux,fix_idle c.fit,trial,zero_smul,add_zero]
  simp only [path,scale,zero_mul,add_zero,h,c.x0,c.v0]

lemma nonzero : c.axis 0 ≠ 0 := by
  rw [c.zeroth]
  exact transverse c.legal.base

theorem derivative : HasDerivAt c.path (p.flow w) 0 := by
  have r : HasDerivAt (trial p w) (w.1^2 • p.lift w) 0 := affine _ _
  have s := fix_rate c.derivative_axis r c.ray_turn c.nonzero c.fit
  rw [p.equations]
  exact (rate_scale p w).prodMk (c.dx.prodMk (c.dv.prodMk s))

lemma good : ∀ᶠ t in 𝓝 (0:ℝ), p.Legal (c.path t) := by
  have e : p.Legal (c.path 0) := c.home.symm ▸ c.legal
  exact c.derivative.continuousAt.eventually (legal_open e)

lemma transverse_axis {t : ℝ} (b : p.joint (c.x t) (c.y t) (c.v t) (c.u t)) :
    c.axis t ⋆₃ c.ray t = 0 := by
  have h : c.axis t = p.ν • (c.y t ×₃ c.u t) :=
    (eq_sub_of_add_eq' b.2).symm
  rw [h,ray,mul_dot,dot_mul,cross_dot_l,mul_zero,mul_zero]

lemma exact_ray (t : ℝ) (a : p.Legal (c.path t))
    (b : p.joint (c.x t) (c.y t) (c.v t) (c.u t)) :
    p.n (c.path t).2 = c.ray t :=
  fix_exact (transverse a.base) (c.transverse_axis b)

end Passage

end
end Three.PoleChart.Site

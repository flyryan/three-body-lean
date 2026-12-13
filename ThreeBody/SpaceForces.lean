module

public import ThreeBody.SpaceEdgeRates

/-! # Projection to the three ordinary Newtonian accelerations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma fromP_rate (M : Masses) {x y z : ℝ → E} {a b c : E}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (hz : HasDerivAt z c t) :
    HasDerivAt (fun s => fromP M (x s) (y s) (z s)) (fromP M a b c) t :=
  ((hz.sub hx).const_smul M.m₁⁻¹).prodMk
    (((hx.sub hy).const_smul M.m₂⁻¹).prodMk ((hy.sub hz).const_smul M.m₃⁻¹))

lemma fromP_shift (M : Masses) (a : ℝ) (x y z d : E) :
    fromP M (a • (x-d)) (a • (y-d)) (a • (z-d)) = a • fromP M x y z := by
  simp only [fromP,Prod.smul_mk,Prod.ext_iff]
  exact ⟨by module,by module,by module⟩

lemma gravity (M : Masses) (p : Phase) (q : Bodies E)
    (h₁ : q.2.1-q.1 = Q p.1.1) (h₂ : q.2.2-q.2.1 = Q p.1.2.1)
    (h₃ : q.2.2-q.1 = -Q p.1.2.2) :
    fromP M ((-c₁ M*vol p) • pull (Q p.1.1))
      ((-c₂ M*vol p) • pull (Q p.1.2.1)) ((-c₃ M*vol p) • pull (Q p.1.2.2)) =
    vol p • M.accel q := by
  have hm₁ := M.h₁
  have hm₂ := M.h₂
  have hm₃ := M.h₃
  have hn (x : E) : pull (-x) = -pull x := by rw [pull,pull,norm_neg,smul_neg]
  rw [Masses.accel,h₁,h₂,h₃,hn]
  simp only [fromP,Prod.smul_mk,Prod.ext_iff,c₁,c₂,c₃]
  refine ⟨?_,?_,?_⟩ <;> match_scalars <;> field_simp

theorem Valid.vel_deriv (H : Valid M e (z t)) (hv : 0 < vol (z t))
    (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => vel M (z s)) ((k * vol (z t)) • M.accel (pos M (z t))) t := by
  have hh := fromP_rate M (H.P₁_deriv hv hz) (H.P₂_deriv hv hz) (H.P₃_deriv hv hz)
  rw [fromP_shift,gravity M (z t) (pos M (z t)) H.edges.1 H.edges.2.1 H.back,
    ← mul_smul] at hh
  exact hh

end ThreeBody.Space

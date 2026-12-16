module

public import ThreeBody.SpatialTurningSpecial

/-! # Choosing a nonzero parameter by polynomial specialization -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Zero

def scaledP (l : ℝ) (b a : ℝ[X]) := p (C (C l)) (C b) (C a) X
def scaledQ (l : ℝ) (b w u : ℝ[X]) := q (C (C l)) (C b) (C w) (C u) X

lemma specP (l t : ℝ) (b a : ℝ[X]) :
    atParam (scaledP l b a) t=p (C l) (C (b.eval t)) (C (a.eval t)) X := by
  simp [atParam,scaledP,p]

lemma specQ (l t : ℝ) (b w u : ℝ[X]) :
    atParam (scaledQ l b w u) t=q (C l) (C (b.eval t)) (C (w.eval t)) (C (u.eval t)) X := by
  simp [atParam,scaledQ,q]

lemma exists_good (hl : l≠0) (b a w u : ℝ[X])
    (h : (b.eval 0=0 ∧ a.eval 0≠0) ∨ (a.eval 0=0 ∧ b.eval 0≠0))
    (hw : w.eval 0=0) (hu : u.eval 0=0) :
    ∃ t : ℝ, t≠0 ∧ IsCoprime (p (C l) (C (b.eval t)) (C (a.eval t)) X)
      (q (C l) (C (b.eval t)) (C (w.eval t)) (C (u.eval t)) X) := by
  have hd (t : ℝ) : (atParam (scaledP l b a) t).natDegree=3 := by
    rw [specP,degree_p hl]
  have hf (t : ℝ) : (atParam (scaledQ l b w u) t).natDegree=6 := by
    rw [specQ,degree_q hl]
  have hp : IsCoprime (atParam (scaledP l b a) 0) (atParam (scaledQ l b w u) 0) := by
    rw [specP,specQ,hw,hu,map_zero]
    exact prime l h
  obtain ⟨t,ht,_⟩ := choose_slope ∅ (mul_ne_zero X_ne_zero (active (hd 0) (hf 0) hp))
  rw [eval_mul,eval_X,resultant_at] at ht
  have hn := left_ne_zero_of_mul ht
  have hr := right_ne_zero_of_mul ht
  rw [←hd t,←hf t] at hr
  have hh : atParam (scaledP l b a) t ≠ 0 := fun hz => by
    have he := hd t
    rw [hz,natDegree_zero] at he
    contradiction
  refine ⟨t,hn,?_⟩
  rw [←specP,←specQ]
  by_contra hc
  exact hr (resultant_eq_zero_iff.mpr ⟨Or.inl hh,hc⟩)

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact

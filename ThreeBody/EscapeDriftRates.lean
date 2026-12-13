module

public import ThreeBody.EscapeDriftBudget

/-! # Bounds for the five derivatives under the comparison envelopes -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {A R δ T t s : ℝ} {F h j : ℝ → ℝ} {v y : ℝ → ℂ}

namespace Drift

namespace Budget
variable (D : Budget A R δ)
include D

lemma weighted (ht : 0 ≤ t) (X : Fits A δ F h v y t) :
    A*(√(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ≤ cost A*δ/(R+t)^2 ∧
    A*(√(F t)/(R+t)^2 + ‖y t‖/(R+t)^3) ≤ cost A*δ/(R+t) := by
  have h₀ : 1+t ≤ R+t := add_le_add_left D.high_one t
  have hb := D.bp
  have hc := D.cp
  have hr := D.rp
  have hd := D.delta
  have ha := D.ap
  have h₁ : √(F t) ≤ linear A*δ*(R+t) :=
    X.1.trans (mul_le_mul_of_nonneg_left h₀ (by positivity))
  have h₂ : ‖y t‖ ≤ quadratic A*δ*(R+t)^2 :=
    X.2.2.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₀ 2)
      (by positivity))
  have hh (i j : ℕ) :
      A*(√(F t)/(R+t)^i + ‖y t‖/(R+t)^j) ≤
      A*(linear A*δ*(R+t)/(R+t)^i + quadratic A*δ*(R+t)^2/(R+t)^j) := by
    gcongr
  constructor
  · refine (hh 3 4).trans_eq ?_
    unfold cost
    field_simp
  · refine (hh 2 3).trans_eq ?_
    unfold cost
    field_simp

lemma oscillator (ht : 0 ≤ t) (X : Fits A δ F h v y t) :
    A*√(F t)*(|h t| + √(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ≤
    3*A^2*linear A*δ^2*(1+t) := by
  have ha := D.ap
  have hb := D.bp
  have hd := D.delta
  have hh := (D.weighted ht X).1.trans (D.price_sq ht)
  have h₁ := mul_le_mul_of_nonneg_left X.2.1 ha.le
  have h₂ := mul_le_mul_of_nonneg_right (one_le_pow₀ D.large (n := 2)) hd.le
  have hm : A*(|h t| + √(F t)/(R+t)^3 + ‖y t‖/(R+t)^4) ≤ 3*A^2*δ := by
    linarith only [hh,h₁,h₂,hd]
  rw [mul_right_comm]
  exact (mul_le_mul hm X.1 (sqrt_nonneg _) (by positivity)).trans_eq (by ring)

lemma velocity (X : Fits A δ F h v y t) :
    A*(√(F t) + ‖v t‖) ≤ 2*A*linear A*δ*(1+t) := by
  refine (mul_le_mul_of_nonneg_left (add_le_add X.1 X.2.2.1) D.ap.le).trans_eq ?_
  ring

lemma rates (H : Drift A R δ T F h j v y) (ht : t ∈ Icc 0 T)
    (X : Fits A δ F h v y t) :
    (∃ f, HasDerivAt F f t ∧ f ≤ 3*A^2*linear A*δ^2*(1+t)) ∧
    (∃ p, HasDerivAt h p t ∧ |p| ≤ cost A*δ/(R+t)^2) ∧
    (∃ q, HasDerivAt j q t ∧ |q| ≤ cost A*δ/(R+t)^2) ∧
    (∃ r, HasDerivAt v r t ∧ ‖r‖ ≤ δ/2) ∧
    (∃ z, HasDerivAt y z t ∧ ‖z‖ ≤ 2*A*linear A*δ*(1+t)) := by
  obtain ⟨_,_,_,_,_,dF,dh,dj,dv,dy,hf,hp,hq,hr,hz⟩ := H.rates t ht
  obtain ⟨hu,hw⟩ := D.weighted ht.1 X
  exact ⟨⟨_,dF,hf.trans (D.oscillator ht.1 X)⟩,⟨_,dh,hp.trans hu⟩,⟨_,dj,hq.trans hu⟩,
    ⟨_,dv,hr.trans (hw.trans (D.price ht.1))⟩,⟨_,dy,hz.trans (D.velocity X)⟩⟩

end Budget
end Drift

end ThreeBody.Release.Escape

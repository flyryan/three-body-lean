module

public import ThreeBody.SpaceNewtonSecCommon

/-! # Linearly growing extra forcing from motion of the reference path and clock. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

def inc (M : Masses) (P V : Triple3) := M.accel (P+V) - M.accel P

variable {d₁ d₂ d₃ H K : ℝ}

lemma vector_three {T : Type} [NormedAddCommGroup T] (a b c d : T) :
    ‖a-d‖ ≤ ‖a-b‖ + ‖b-c‖ + ‖c-d‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ c _).trans
    (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ b _) le_rfl)

lemma clock_shift {L : ℝ} (hh : Bound α H H s t)
    (h₁ : ‖A-B‖ ≤ L*β) (h₂ : ‖B-V‖ ≤ L*(1536*ρ*α)) (h₃ : ‖V‖ ≤ L*ρ) :
    ‖s^2 • A-t^2 • V‖ ≤ H^2*L*β + 1538*(H^2*L)*ρ*α := by
  have hc := hh.mul hh
  rw [sq s,sq t,sq H]
  refine (vector_three _ ((s*s) • B) ((s*s) • V) _).trans ?_
  rw [← smul_sub,← smul_sub,← sub_smul,norm_smul,norm_smul,norm_smul]
  have hm := mul_le_mul hc.left h₁ (norm_nonneg _) hc.pos
  have hn := mul_le_mul hc.left h₂ (norm_nonneg _) hc.pos
  have hz := mul_le_mul hc.rise h₃ (norm_nonneg _) ((norm_nonneg _).trans hc.rise)
  exact (add_le_add (add_le_add hm hn) hz).trans_eq (by ring)

lemma shift (M : Masses)
    (ha : 1/128 ≤ d₁) (hb : 1/128 ≤ d₂) (hc : 1/128 ≤ d₃)
    (hp : Tight.Separated P (d₁+2*ρ) (d₂+2*ρ) (d₃+2*ρ))
    (hq : Tight.Separated Q (d₁+2*ρ) (d₂+2*ρ) (d₃+2*ρ))
    (hu : ‖A‖ ≤ ρ) (hv : ‖B‖ ≤ ρ) (h : ‖P-Q‖ ≤ (1/2)*α) (hh : Bound α H H s t) :
    let L := H^2 * Tight.growth M d₁ d₂ d₃
    ‖s^2 • inc M P A - t^2 • inc M Q B‖ ≤ L*‖A-B‖ + 1538*L*ρ*α := by
  have ha' : 0 < d₁ := by linarith
  have hb' : 0 < d₂ := by linarith
  have hc' : 0 < d₃ := by linarith
  have hv' : 0 ≤ ρ := (norm_nonneg _).trans hv
  have hL : 0 ≤ Tight.growth M d₁ d₂ d₃ := by
    have hg := M.grav
    have hm₂ := M.h₂
    have hm₃ := M.h₃
    exact le_max_of_le_left (by positivity)
  refine clock_shift (A:=inc M P A) (B:=inc M P B) (V:=inc M Q B) hh ?_ (accel_shift M ha hb hc hp hq hv h) ?_
  · unfold inc
    rw [sub_sub_sub_cancel_right]
    have H := Tight.accel_response M ha' hb' hc'
      (hp.transfer (Q:=P+A) (by simpa using hu)) (hp.transfer (Q:=P+B) (by simpa using hv))
    rwa [add_sub_add_left_eq_sub] at H
  unfold inc
  have H := Tight.accel_response M ha' hb' hc'
    (hq.transfer (Q:=Q+B) (by simpa using hv)) (hq.relax hv')
  rw [add_sub_cancel_left] at H
  exact H.trans (mul_le_mul_of_nonneg_left hv hL)

end Ribbon.Sec

end Newton

end ThreeBody.Space

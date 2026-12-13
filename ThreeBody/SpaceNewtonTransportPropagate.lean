module

public import ThreeBody.SpaceNewtonTransportRound

/-! # A matrix bound for correlated errors with arbitrary additive disturbances. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

lemma mix {a b c k A B : ℝ} (hc : 0 < c) (hk : 0 < k)
    (ha : a^2 ≤ c*A) (hb : k*b^2 ≤ B) :
    (a+b)^2 ≤ (c + 1/k)*(A+B) := by
  have he : (a+b)^2 + (a - c*k*b)^2/(c*k) = (c+1/k)*(a^2/c+k*b^2) := by
    field_simp
    ring
  refine (le_add_of_nonneg_right (show 0 ≤ (a - c*k*b)^2/(c*k) by positivity)).trans ?_
  rw [he]
  exact mul_le_mul_of_nonneg_left (add_le_add
    ((div_le_iff₀ hc).mpr (ha.trans_eq (mul_comm _ _))) hb) (by positivity)

def propagate [DecidableEq ι] (K S : ℕ) (A H : Grid ι) (d : ℕ) (r : ι → ℚ) :
    Grid ι :=
  fun i j => roundUp (imageNum A H) d i j + diag (allowance S K r) i j

theorem Supported.next [DecidableEq ι] {d : ℕ} (hk : 0 < K) (hd : 0 < d)
    {x y : ι → ℝ} {A H : Grid ι} {r : ι → ℚ} (hx : Supported K S m H x)
    (he : ∀ i, |y i - act A d x i| ≤ (r i:ℝ)) :
    Supported K S (m+1) (propagate K S A H d r) y := by
  intro w
  have hc : 0 < ((K:ℝ)+m)/K := by positivity
  have ha := hx (dual A d w)
  rw [←observe_dual,image_form] at ha
  have h₁ := ha.trans (mul_le_mul_of_nonneg_left (roundUp_bound _ hd w) hc.le)
  have h₂ := box_form S K (x := fun i => y i - act A d x i) he w
  have hs := mix hc (Nat.cast_pos.mpr hk) h₁ h₂
  have heq : observe w (fun i => y i - act A d x i) = observe w y - observe w (act A d x) := by
    simp only [observe,mul_sub,Finset.sum_sub_distrib]
  rw [heq,←mul_add,add_sub_cancel,←add_div,add_assoc] at hs
  unfold propagate
  rw [form_sum,Nat.cast_add,Nat.cast_one]
  exact hs

lemma Supported.entry {x : ι → ℝ} {H : Grid ι} (hx : Supported K S m H x) (i : ι) :
    ((S:ℝ) * x i)^2 ≤ ((K:ℝ)+m)/K * H i i := by
  classical
  have h := hx (fun j => if j = i then 1 else 0)
  simpa [observe,form,mul_ite] using h

end Transport

end Newton

end ThreeBody.Space

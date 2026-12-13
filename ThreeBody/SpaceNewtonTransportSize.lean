module

public import ThreeBody.SpaceNewtonTransportTable

/-! # Turning the support bound into three-dimensional Cartesian radii. -/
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

def block (H : Square) (j : Fin 7) : ℤ :=
  read H (j,0) (j,0) + read H (j,1) (j,1) + read H (j,2) (j,2)

def ceiling (K S m : ℕ) (g : ℤ) : ℚ :=
  (((((K+m)*g.toNat)/K).sqrt.succ:ℕ):ℚ)/S

lemma ceiling_bound (hk : 0 < K) (hs : 0 < S) {g : ℤ} {r : ℝ}
    (h : ((S:ℝ) * r)^2 ≤ ((K:ℝ)+m)/K * g) :
    r ≤ (ceiling K S m g:ℝ) := by
  let a := (((K+m)*g.toNat)/K).sqrt.succ
  have h₀ : (K+m)*g.toNat < a^2*K :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_sqrt' _)
  have h₁ : ((K:ℝ)+m)*g.toNat < (a:ℝ)^2*K := by exact_mod_cast h₀
  have h₂ : (g:ℝ) ≤ g.toNat := by exact_mod_cast Int.self_le_toNat g
  have hr : ((S:ℝ) * r)^2 ≤ (a:ℝ)^2 := by
    refine h.trans ?_
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans h₁.le
  have ht := (le_abs_self _).trans (sq_le_sq.mp hr)
  rw [abs_of_nonneg (Nat.cast_nonneg a),mul_comm] at ht
  rw [ceiling,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  exact (le_div_iff₀ (by positivity)).mpr ht

def rows (q v : Triple3) (μ : E) : Fin 7 → E :=
  ![q.1,q.2.1,q.2.2,v.1,v.2.1,v.2.2,μ]

noncomputable def flat (q v : Triple3) (μ : E) (i : Axis) : ℝ :=
  rows q v μ i.1 i.2

variable {H : Square} {μ : E}

lemma Supported.row (hk : 0 < K) (hs : 0 < S)
    (hx : Supported K S m (read H) (flat Q V μ)) (j : Fin 7) :
    ‖rows Q V μ j‖ ≤ (ceiling K S m (block H j):ℝ) := by
  apply ceiling_bound hk hs
  have h (a : Fin 3) := hx.entry (j,a)
  rw [mul_pow,norm3,block,Int.cast_add,Int.cast_add]
  have hw := add_le_add (add_le_add (h 0) (h 1)) (h 2)
  simp only [flat,mul_pow] at hw
  simpa only [mul_add] using hw

end Transport

end Newton

end ThreeBody.Space

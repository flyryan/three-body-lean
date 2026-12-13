module

public import ThreeBody.SpaceNewtonSurfaceHigh

/-! # Directed integer Horner bounds with one fixed denominator per sample. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

/-- Avoid rational powers with denominators that grow with degree.
Every multiplication by the nonnegative coordinate rounds downward. -/
def down (r : ℚ) : Coeff → ℤ
  | [] => 0
  | a::l => a + r.num * down r l / r.den

def lower (b : Track) (r : ℚ) := (down r (squareZ b.q):ℚ) / b.scale^2

def upper (b : Track) (r : ℚ) :=
  -(down r (opposite (squareZ b.q)):ℚ) / b.scale^2

def test (b : Track) (r : ℚ) (inside : Bool) :=
  if inside then decide (b.dq < 3/5 ∧ upper b r < (3/5-b.dq)^2)
  else decide ((3/5+b.dq)^2 < lower b r)

lemma down_one (r : ℚ) (a : ℤ) :
    ((r.num*a/r.den:ℤ):ℝ) ≤ (r:ℝ)*a := by
  rw [Rat.cast_def,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr r.den_pos)]
  exact_mod_cast Int.ediv_mul_le (r.num*a)
    (by exact_mod_cast r.den_pos.ne' : (r.den:ℤ) ≠ 0)

theorem down_ok (f : Coeff) (hr : 0 ≤ (r:ℝ)) :
    (down r f:ℝ) ≤ ev f r := by
  induction f with
  | nil => simp [ev,down]
  | cons a l ih =>
    rw [ev,down,Int.cast_add]
    exact add_le_add le_rfl ((down_one _ _).trans (mul_le_mul_of_nonneg_left ih hr))

lemma lower_ok (b : Track) (hr : 0 ≤ (r:ℝ)) :
    (lower b r:ℝ) ≤ ‖fitted b.scale b.q r‖^2 := by
  rw [←norm_sq_at,lower]
  push_cast
  exact div_le_div_of_nonneg_right (down_ok _ hr) (sq_nonneg _)

lemma upper_ok (b : Track) (hr : 0 ≤ (r:ℝ)) :
    ‖fitted b.scale b.q r‖^2 ≤ (upper b r:ℝ) := by
  rw [←norm_sq_at,upper]
  push_cast
  have he := down_ok (opposite (squareZ b.q)) hr
  rw [opposite_ev] at he
  exact div_le_div_of_nonneg_right (by linarith only [he]) (sq_nonneg _)

def Side (inside : Bool) (d : ℝ) : Prop :=
  if inside then d < 3/5 else 3/5 < d

theorem test_ok {flag : Bool} (hc : Tracking b U V₀ A₀)
    (hr : (r:ℝ) ∈ Icc (0:ℝ) 1) (ht : test b r flag = true) :
    Side flag ‖U r‖ := by
  cases flag with
  | false =>
    have hs := (Rat.cast_lt (K := ℝ)).mpr
      (show (3/5+b.dq)^2 < lower b r from of_decide_eq_true ht)
    push_cast at hs
    exact over hc hr (hs.trans_le (lower_ok b hr.1))
  | true =>
    have hh : b.dq < 3/5 ∧ upper b r < (3/5-b.dq)^2 := of_decide_eq_true ht
    have hd := (Rat.cast_lt (K := ℝ)).mpr hh.1
    have hs := (Rat.cast_lt (K := ℝ)).mpr hh.2
    push_cast at hd hs
    exact under hc hr hd ((upper_ok b hr.1).trans_lt hs)

end Surface

end Newton

end ThreeBody.Space

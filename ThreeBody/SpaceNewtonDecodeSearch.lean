module

public import ThreeBody.SpaceNewtonDecodeNoise

/-! # A rational bisection that tolerates errors on the target side -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

def arithmetic (x : ℚ) : Coeff → ℚ
  | [] => 0
  | c::l => c + x * arithmetic x l

theorem arithmetic_cast (x : ℚ) (p : Coeff) : (arithmetic x p:ℝ) = ev p x := by
  induction p with
  | nil => simp [arithmetic,ev]
  | cons a l ih => rw [arithmetic,ev,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,ih]

/-- The invariant keeps the true argument within the displayed radius
plus the analytic allowance. No knowledge of that allowance is needed
to decide the direction. -/
def splitAt (p : Coeff) (a : ℚ) (b : ℚ × ℚ) : ℚ × ℚ :=
  let d := b.2/2
  if (0:ℚ) ≤ sign (linear p) * (a - arithmetic b.1 p)
  then (b.1+d,d) else (b.1-d,d)

def locate (p : Coeff) (a : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0,1)
  | n+1 => splitAt p a (locate p a n)

structure Near (x d : ℝ) (b : ℚ × ℚ) : Prop where
  radius : 0 < (b.2:ℝ)
  unit : |(b.1:ℝ)| + b.2 ≤ 1
  error : |(b.1:ℝ) - x| ≤ b.2 + d

variable {b : ℚ × ℚ}

lemma Near.positive (h : Near x d b) : |(b.1:ℝ)| ≤ 1 :=
  (le_add_of_nonneg_right h.radius.le).trans h.unit

lemma Near.right (h : Near x d b) (hu : (b.1:ℝ)-x ≤ d) :
    Near x d (b.1+b.2/2,b.2/2) := by
  obtain ⟨hr,he,ht⟩ := h
  constructor
  · simp only [Rat.cast_div,Rat.cast_ofNat]; exact half_pos hr
  · simp only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
    have hw := abs_le.mp (show |(b.1:ℝ)| ≤ 1 - b.2 by linarith)
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  rw [abs_le] at ht ⊢
  constructor <;> linarith

lemma Near.left (h : Near x d b) (hl : x-(b.1:ℝ) ≤ d) :
    Near x d (b.1-b.2/2,b.2/2) := by
  obtain ⟨hr,he,ht⟩ := h
  constructor
  · simp only [Rat.cast_div,Rat.cast_ofNat]; exact half_pos hr
  · simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
    have hw := abs_le.mp (show |(b.1:ℝ)| ≤ 1 - b.2 by linarith)
    rw [←le_sub_iff_add_le,abs_le]
    constructor <;> linarith
  simp only [Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat]
  rw [abs_le] at ht ⊢
  constructor <;> linarith

variable (hx : |x| ≤ 1) (hd : 0 ≤ d)
  (hp : 0 < (gain p:ℝ))
  (hz : |(a₀:ℝ)-ev p x| ≤ (gain p:ℝ)*d)

include hx hd hp hz

lemma shrink (hb : Near x d b) : Near x d (splitAt p a₀ b) := by
  have hu : |(sign (linear p):ℝ)*((a₀:ℝ)-ev p x)| ≤ (gain p:ℝ)*d := by
    rwa [abs_mul,sign_abs,one_mul]
  unfold splitAt
  dsimp only
  split
  · rename_i h
    apply hb.right
    rcases le_total (b.1:ℝ) x with h₁|h₁
    · exact (sub_nonpos.mpr h₁).trans hd
    have hv := (Rat.cast_le (K:=ℝ)).mpr h
    rw [Rat.cast_zero,Rat.cast_mul,Rat.cast_intCast,Rat.cast_sub,arithmetic_cast] at hv
    apply le_of_mul_le_mul_left _ hp
    linarith only [secant p hx hb.positive h₁,(abs_le.mp hu).2,hv]
  rename_i h
  apply hb.left
  rcases le_total x (b.1:ℝ) with h₁|h₁
  · exact (sub_nonpos.mpr h₁).trans hd
  have hv := (Rat.cast_lt (K:=ℝ)).mpr (lt_of_not_ge h)
  rw [Rat.cast_zero,Rat.cast_mul,Rat.cast_intCast,Rat.cast_sub,arithmetic_cast] at hv
  apply le_of_mul_le_mul_left _ hp
  linarith only [secant p hb.positive hx h₁,(abs_le.mp hu).1,hv]

theorem locate_ok (n : ℕ) :
    Near x d (locate p a₀ n) ∧ ((locate p a₀ n).2:ℝ) = 1/2^n := by
  induction n with
  | zero =>
    refine ⟨⟨by norm_num [locate], by norm_num [locate], ?_⟩,by norm_num [locate]⟩
    simpa [locate] using hx.trans (le_add_of_nonneg_right hd)
  | succ n ih =>
    rw [locate]
    refine ⟨shrink hx hd hp hz ih.1,?_⟩
    unfold splitAt
    dsimp only
    split <;> simp only [Rat.cast_div,Rat.cast_ofNat,ih.2,pow_succ] <;> ring

end Ribbon.Recover

end Newton

end ThreeBody.Space

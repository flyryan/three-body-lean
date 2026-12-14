module

public import ThreeBody.SpaceNewtonRibbonMask

/-! # Exact univariate packing of bivariate products without trusting the proposal -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}

/-- A joint derivation of a real value and a signed integer encoding it.
The low `n` places have already been removed. The bookkeeping consists
of an absolute weight, a bound on the degree in x, and an exclusive bound
on the encoded exponent i*S+j. No uniqueness of a derivation is needed. -/
inductive Rep (p S : ℕ) (x t : ℝ) (n : ℕ) :
    ℕ → ℕ → ℕ → ℤ → ℝ → Prop where
  | nil : Rep p S x t n 0 0 0 0 0
  | term (i j : ℕ) (c : ℤ) (hc : n ≤ i * S + j) :
      Rep p S x t n c.natAbs j (i*S+j+1) (((2^p:ℕ):ℤ)^(i*S+j-n) * c)
        ((c : ℝ) * t^i * x^j)
  | plus {a b l c r q : ℕ} {U V : ℤ} {α β : ℝ} :
      Rep p S x t n a b l U α → Rep p S x t n c r q V β →
      Rep p S x t n (a+c) (max b r) (max l q) (U+V) (α+β)
  | widen {a b l c r q : ℕ} {U : ℤ} {α : ℝ} :
      Rep p S x t n a b l U α → a ≤ c → b ≤ r → l ≤ q →
      Rep p S x t n c r q U α

lemma Rep.stop (h : Rep p S x t n a b l Z y) (hl : l ≤ n) : y = 0 := by
  induction h with
  | nil => rfl
  | term => omega
  | plus _ _ f g => rw [f (by omega), g (by omega), add_zero]
  | widen _ _ _ _ ih => exact ih (by omega)

lemma Rep.peel (h : Rep p S x t n a b l Z y) (hs : b < S) :
    ∃ (c v : ℤ) (w : ℝ), Z = c + ((2^p:ℕ):ℤ)*v ∧
      y = (c:ℝ) * t^(n/S) * x^(n%S) + w ∧ c.natAbs ≤ a ∧
      Rep p S x t (n+1) a b l v w := by
  induction h with
  | nil => exact ⟨0,0,0,by simp,by simp,by simp,.nil⟩
  | term i j c hij =>
    rcases eq_or_lt_of_le hij with he | hg
    · have hu : n/S = i := by
        rw [he, Nat.add_comm, mul_comm i, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hs, zero_add]
      have hw : n%S = j := by
        rw [he, Nat.add_comm, mul_comm i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
      exact ⟨c, 0, 0, by simp [he], by rw [hu, hw, add_zero], le_rfl,
        .widen .nil (by omega) (by omega) (by omega)⟩
    · refine ⟨0,_,_,?_,by simp,by simp, .term i j c hg⟩
      rw [show i*S+j-n = i*S+j-(n+1)+1 by omega, pow_succ']
      ring
  | plus h₁ h₂ f g =>
    obtain ⟨c₁,v₁,w₁,hc₁,he₁,hd₁,hp₁⟩ := f (by omega)
    obtain ⟨c₂,v₂,w₂,hc₂,he₂,hd₂,hp₂⟩ := g (by omega)
    refine ⟨c₁+c₂,v₁+v₂,w₁+w₂,?_,?_,(Int.natAbs_add_le c₁ c₂).trans
      (Nat.add_le_add hd₁ hd₂), .plus hp₁ hp₂⟩
    · rw [hc₁,hc₂]; ring
    · rw [he₁,he₂,Int.cast_add]; ring
  | widen _ ha hb hl f =>
    obtain ⟨c,v,w,hc,he,hd,hp⟩ := f (by omega)
    exact ⟨c,v,w,hc,he,hd.trans ha, .widen hp ha hb hl⟩

lemma Rep.bound (h : Rep p S x t n W b l Z y) (hs : b < S)
    (hp : 0 < p) (hb : W + 2*a < 2^p) (hx : |x| ≤ 1) (ht : |t| ≤ 1)
    (hl : l ≤ n + N) (mz : Fits p a N Z) :
    |y| ≤ (N:ℝ)*a := by
  induction N generalizing n Z y with
  | zero => simp [h.stop (by omega)]
  | succ N ih =>
    obtain ⟨c,v,w,hc,he,hd,hrep⟩ := h.peel hs
    rw [hc] at mz
    obtain ⟨hca,hv⟩ := small_digit hp hb hd mz
    have hw := ih hrep (by omega) hv
    have ht' : |t|^(n/S) ≤ 1 := pow_le_one₀ (abs_nonneg _) ht
    have hx' : |x|^(n%S) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
    have hca' : |(c:ℝ)| ≤ a := by
      have hh : |c| ≤ (a:ℤ) := abs_le.mpr (by omega)
      exact_mod_cast hh
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_pow, abs_pow]
    have h1 := mul_le_mul hca' ht' (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hx' (by positivity) (by positivity)
    push_cast
    linarith

lemma Rep.mul_term (h : Rep p S x t 0 W b l Z y) (i j : ℕ) (c : ℤ) :
    Rep p S x t 0 (W*c.natAbs) (b+j) (l+(i*S+j+1))
      (Z * (((2^p:ℕ):ℤ)^(i*S+j-0)*c)) (y * ((c:ℝ)*t^i*x^j)) := by
  induction h with
  | nil =>
    rw [zero_mul, zero_mul, zero_mul]
    exact .widen .nil le_rfl (by omega) (by omega)
  | term i' j' c' =>
    have hh := Rep.term (p:=p) (S:=S) (x:=x) (t:=t) (n:=0)
      (i'+i) (j'+j) (c'*c) (by omega)
    rw [Int.natAbs_mul, add_mul, show i'*S+i*S+(j'+j) = i'*S+j'+(i*S+j) by omega,
      Nat.sub_zero, pow_add, Int.cast_mul, pow_add t, pow_add x] at hh
    rw [Nat.sub_zero, Nat.sub_zero,
      show ((2^p:ℕ):ℤ)^(i'*S+j') * c' * (((2^p:ℕ):ℤ)^(i*S+j)*c)
        = (((2^p:ℕ):ℤ)^(i'*S+j') * ((2^p:ℕ):ℤ)^(i*S+j)) * (c'*c) by ring,
      show (c':ℝ)*t^i'*x^j'*((c:ℝ)*t^i*x^j)
        = (c':ℝ)*c*(t^i'*t^i)*(x^j'*x^j) by ring]
    refine hh.widen le_rfl le_rfl ?_
    omega
  | plus _ _ f g =>
    rw [add_mul,add_mul,add_mul]
    exact .widen (.plus f g) le_rfl (by omega) (by omega)
  | widen _ ha _ _ f => exact .widen f (Nat.mul_le_mul_right _ ha) (by omega) (by omega)

lemma Rep.mul (h : Rep p S x t 0 W b l Z y) (g : Rep p S x t 0 a c q U z) :
    Rep p S x t 0 (W*a) (b+c) (l+q) (Z*U) (y*z) := by
  induction g with
  | nil =>
    rw [mul_zero,mul_zero,mul_zero]
    exact .widen .nil le_rfl (by omega) (by omega)
  | term i j c => exact h.mul_term i j c
  | plus _ _ f g =>
    rw [mul_add,mul_add,mul_add]
    exact .widen (.plus f g) le_rfl (by omega) (by omega)
  | widen _ ha _ _ f => exact .widen f (Nat.mul_le_mul_left _ ha) (by omega) (by omega)

end Ribbon

end Newton

end ThreeBody.Space

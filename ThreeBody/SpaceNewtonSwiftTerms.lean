module

public import ThreeBody.SpaceNewtonSwiftFee

/-! # Coefficient identities with arbitrary trailing zeros. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
namespace Swift
variable {p q : Coeff} {a b c : ℤ} {i j : ℕ}

lemma eval_head (p : Coeff) (x : ℝ) :
    ev p x = (p.headD 0:ℝ) + x * ev p.tail x := by
  cases p <;> simp [ev]

lemma same_head (he : ∀ x : ℝ, 0 < x → ev p x = ev q x) :
    p.headD 0 = q.headD 0 := by
  have h₁ : Tendsto (ev p) (𝓝[>] (0:ℝ)) (𝓝 (ev p 0)) :=
    (ev_deriv p 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (ev q) (𝓝[>] (0:ℝ)) (𝓝 (ev q 0)) :=
    (ev_deriv q 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have eq := tendsto_nhds_unique (h₁.congr'
    (show ev p =ᶠ[𝓝[>] (0:ℝ)] ev q from by
      filter_upwards [self_mem_nhdsWithin] with x hx using he x hx)) h₂
  rw [ev_first,ev_first] at eq
  exact_mod_cast eq

lemma fee_congr (k : ℕ) (he : ∀ x : ℝ, 0 < x → ev p x = ev q x) :
    fee k p = fee k q := by
  suffices ∀ n, p.length ≤ n → q.length ≤ n → fee k p = fee k q from
    this _ (le_max_left _ _) (le_max_right _ _)
  intro n
  induction n generalizing k p q with
  | zero =>
    intro hp hq
    simp only [Nat.le_zero,List.length_eq_zero_iff] at hp hq
    rw [hp,hq]
  | succ n ih =>
    intro hp hq
    have hh := same_head he
    have ht : ∀ x : ℝ, 0 < x → ev p.tail x = ev q.tail x := by
      intro x hx
      have hn := he x hx
      rw [eval_head p,eval_head q,hh] at hn
      exact mul_left_cancel₀ hx.ne' (add_left_cancel hn)
    rw [fee_head k p,fee_head k q,hh,ih (k+1) ht
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)]

/-- Coefficients of k p + X p'. This definition is linear-time. -/
def theta : ℕ → Coeff → Coeff
  | _, [] => []
  | k, c::p => (k*c)::theta (k+1) p

lemma theta_eval (k : ℕ) (p : Coeff) (x : ℝ) :
    ev (theta k p) x = k * ev p x + x * ev (derivative p) x := by
  induction p generalizing k with
  | nil => simp [theta,derivative,ev]
  | cons a p ih =>
    rw [theta,ev,ih,derivative,plus_ev,ev,ev]
    push_cast
    ring

lemma fee_theta (hk : 0 < k) (p : Coeff) : fee k (theta k p) = cost p := by
  induction p generalizing k with
  | nil => simp [theta,fee,cost]
  | cons a p ih =>
    rw [theta,fee,cost,ih (Nat.succ_pos k)]
    have hn : max 1 k = k := max_eq_right hk
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    congr 1
    apply le_antisymm (up_le.mpr (by rw [hn,mul_comm]))
    have hi := low_up k (k*a.natAbs)
    rw [hn] at hi
    nth_rw 1 [mul_comm k] at hi
    exact le_of_mul_le_mul_right hi hk

theorem reconstruct (p : Coeff) :
    cost p = (p.headD 0).natAbs + fee 0 (theta 0 p) := by
  cases p with
  | nil => simp [theta,fee,cost]
  | cons a p => simp [theta,fee,cost,fee_theta]

end Swift

end Newton

end ThreeBody.Space

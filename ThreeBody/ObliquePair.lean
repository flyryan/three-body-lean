module

public import ThreeBody.ObliqueAllTime

/-! # Scalar interface for two putative binary releases at the same initial scale -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Binary

/-- Pull both tracks back to the first track's physical clock. -/
structure Branch where
  u : ℝ → ℝ
  H : ℝ → ℝ
  C : ℝ → ℝ
  S : ℝ → ℝ
  r : ℝ → ℝ
  v : ℝ → ℝ
  j : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  W : ℝ → ℝ

def delta (P Q : Branch) (a : ℝ → ℝ) (t : ℝ) :=
  |P.C t - Q.C t| + |P.r t - Q.r t| + |P.v t - Q.v t| + |P.H t - Q.H t| / a t ^ 2

structure Path (P : Branch) (a ρ : ℝ → ℝ) (T ε s K : ℝ) : Prop where
  uc : ContinuousOn P.u (Ico 0 T)
  Hc : ContinuousOn P.H (Icc 0 T)
  Cc : ContinuousOn P.C (Icc 0 T)
  rc : ContinuousOn P.r (Icc 0 T)
  vc : ContinuousOn P.v (Icc 0 T)
  rest : P.u 0 = 0
  start : P.H 0 = 0
  finish : P.H T = 0
  radius : P.r 0 = 1
  still : P.v 0 = 0
  speed : ∀ t ∈ Ioo 0 T, 0 < P.u t
  lower : ∀ t ∈ Ioo 0 T, s * (1 - a t) / a t ≤ P.u t ^ 2
  spin : ∀ t ∈ Ioo 0 T, |P.H t| ≤ K * ε^3 * a t^2
  bounds : ∀ t ∈ Ioo 0 T, |P.C t| ≤ K ∧ |P.S t| ≤ K ∧ |P.r t| ≤ K ∧
    |P.v t| ≤ K ∧ |P.j t| ≤ K ∧ |P.W t| ≤ K ∧ |P.g t| ≤ K
  du : ∀ t ∈ Ioo 0 T, HasDerivAt P.u
    ((s / a t^2 - P.H t^2 / a t^3 + ε^3 * P.f t * a t) * ρ t) t
  dH : ∀ t ∈ Ioo 0 T, HasDerivAt P.H (ε^3 * P.g t * a t^2 * P.S t * ρ t) t
  dC : ∀ t ∈ Ioo 0 T, HasDerivAt P.C (P.H t * P.S t * (1 / a t^2 + P.j t) * ρ t) t
  dr : ∀ t ∈ Ioo 0 T, HasDerivAt P.r (P.v t * ρ t) t
  dv : ∀ t ∈ Ioo 0 T, HasDerivAt P.v (ε^3 * P.W t * ρ t) t

/-- The Lipschitz error in gS only needs to be at most λ times delta.
No control of the inverse clocks is required as additional data. -/
structure Pair (P Q : Branch) (a : ℝ → ℝ) (T ε s lam K : ℝ) : Prop where
  small : 0 < ε
  time : 0 < T
  cap : T ≤ K
  ac : ContinuousOn a (Icc 0 T)
  unit : a 0 = 1
  binary : a T = 0
  gap : ∀ t ∈ Ioo 0 T, a t ∈ Ioo (0:ℝ) 1
  da : ∀ t ∈ Ioo 0 T, HasDerivAt a (-P.u t) t
  left : Path P a (fun _ => 1) T ε s K
  right : Path Q a (fun t => P.u t / Q.u t) T ε s K
  lipschitz : ∀ t ∈ Ioo 0 T,
    |P.f t - Q.f t| ≤ K * delta P Q a t ∧
    |P.S t - Q.S t| ≤ K * delta P Q a t ∧
    |P.j t - Q.j t| ≤ K * delta P Q a t ∧
    |P.W t - Q.W t| ≤ K * delta P Q a t ∧
    |P.g t * P.S t - Q.g t * Q.S t - 3*lam*(P.C t - Q.C t)| ≤ lam * delta P Q a t

structure Identical (P Q : Branch) (T : ℝ) : Prop where
  angle : P.C 0 = Q.C 0
  agree : ∀ t ∈ Ioo 0 T, P.C t = Q.C t ∧ P.r t = Q.r t ∧
    P.v t = Q.v t ∧ P.H t = Q.H t ∧ P.u t = Q.u t

lemma delta_controls {P Q : Branch} {a : ℝ → ℝ} (ht : a t ∈ Ioo (0:ℝ) 1) :
    0 ≤ delta P Q a t ∧ |P.C t - Q.C t| ≤ delta P Q a t ∧
    |P.r t - Q.r t| ≤ delta P Q a t ∧ |P.H t - Q.H t| ≤ delta P Q a t := by
  have h : |P.H t - Q.H t| ≤ |P.H t - Q.H t| / a t^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht.1)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
  unfold delta
  have h₁ := abs_nonneg (P.C t - Q.C t)
  have h₂ := abs_nonneg (P.r t - Q.r t)
  have h₃ := abs_nonneg (P.v t - Q.v t)
  have h₄ := abs_nonneg (P.H t - Q.H t)
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [h,h₁,h₂,h₃,h₄]

end Binary

end ThreeBody.Release.Oblique

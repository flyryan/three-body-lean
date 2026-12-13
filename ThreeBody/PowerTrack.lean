module

public import ThreeBody.OneCutoff

/-! # The normalized close pair up to the first transverse focus -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- A single drop in units where the initial close gap is one. Functions
are defined on the real line, with assumptions only on the indicated interval. -/
structure Track where
  ε : ℝ
  T : ℝ
  a : ℝ → ℝ
  u : ℝ → ℝ
  θ : ℝ → ℝ
  W : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ

/-- Neither one-sided derivatives at the ends nor continuity of the
coefficients is needed. The close gap stays positive even at the focus. -/
structure Law (P : Track) : Prop where
  small : 0 < P.ε
  time : 0 < P.T
  ac : ContinuousOn P.a (Icc 0 P.T)
  uc : ContinuousOn P.u (Icc 0 P.T)
  θc : ContinuousOn P.θ (Icc 0 P.T)
  Wc : ContinuousOn P.W (Icc 0 P.T)
  gap : ∀ t ∈ Icc 0 P.T, 0 < P.a t
  speed : ∀ t ∈ Icc 0 P.T, 0 ≤ P.u t
  tilt : ∀ t ∈ Icc 0 P.T, P.θ t ∈ Icc (0:ℝ) 1
  unit : P.a 0 = 1
  rest : P.u 0 = 0
  initial : P.θ 0 = 1
  focus : P.θ P.T = 0
  zero : P.W 0 = 0
  da : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.a (-P.u t) t
  du : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.u (P.f t / P.a t ^ 2) t
  dθ : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.θ
    (-(P.ε ^ 3) * P.W t * (1 / P.a t ^ 2 + P.j t)) t
  dW : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.W (P.g t * P.a t ^ 2 * P.θ t) t

/-- Coefficient comparisons on the open interval, in physical time. -/
def Close (P : Track) (s lam δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T, |P.f t - s| ≤ δ ∧ |P.g t - 3 * lam| ≤ δ ∧ |P.j t| ≤ δ

lemma Close.mono {P : Track} {s lam δ η : ℝ} (h : Close P s lam δ) (le : δ ≤ η) :
    Close P s lam η := fun t ht =>
  ⟨(h t ht).1.trans le, (h t ht).2.1.trans le, (h t ht).2.2.trans le⟩

end ThreeBody.Release.Power

module

public import ThreeBody.PowerTime

/-! # A changing triangle up to first alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique

structure Track where
  ε : ℝ
  T : ℝ
  a : ℝ → ℝ
  u : ℝ → ℝ
  H : ℝ → ℝ
  C : ℝ → ℝ
  S : ℝ → ℝ
  f : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ

/-- All rates are in physical time for a unit initial close gap.
At a terminal binary only the gap is required to extend continuously. -/
structure Law (P : Track) (s : ℝ) : Prop where
  small : 0 < P.ε
  time : 0 < P.T
  ac : ContinuousOn P.a (Icc 0 P.T)
  uc : ContinuousOn P.u (Ico 0 P.T)
  Hc : ContinuousOn P.H (Ico 0 P.T)
  Cc : ContinuousOn P.C (Ico 0 P.T)
  Sc : ContinuousOn P.S (Ico 0 P.T)
  gap : ∀ t ∈ Ico 0 P.T, 0 < P.a t
  circle : ∀ t ∈ Ico 0 P.T, P.C t ^ 2 + P.S t ^ 2 = 1
  sine : ∀ t ∈ Ico 0 P.T, 0 < P.S t
  unit : P.a 0 = 1
  rest : P.u 0 = 0
  zero : P.H 0 = 0
  finish : 0 < P.a P.T →
    ContinuousOn P.u (Icc 0 P.T) ∧ ContinuousOn P.H (Icc 0 P.T) ∧
    ContinuousOn P.C (Icc 0 P.T) ∧ ContinuousOn P.S (Icc 0 P.T) ∧ P.S P.T = 0
  da : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.a (-P.u t) t
  du : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.u
    (s / P.a t ^ 2 - P.H t ^ 2 / P.a t ^ 3 + P.ε ^ 3 * P.f t * P.a t) t
  dH : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.H (P.ε ^ 3 * P.g t * P.a t ^ 2 * P.S t) t
  dC : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.C
    (P.H t * P.S t * (1 / P.a t ^ 2 + P.j t)) t
  dS : ∀ t ∈ Ioo 0 P.T, HasDerivAt P.S
    (-(P.H t) * P.C t * (1 / P.a t ^ 2 + P.j t)) t

structure Control (P : Track) (K : ℝ) : Prop where
  radius : ∀ t ∈ Ioo 0 P.T, P.a t ≤ K
  speed : ∀ t ∈ Ioo 0 P.T, P.a t * P.u t ^ 2 ≤ K
  spin : ∀ t ∈ Ioo 0 P.T, P.H t ^ 2 ≤ K * P.a t
  force : ∀ t ∈ Ioo 0 P.T, |P.f t| ≤ K
  torque : ∀ t ∈ Ioo 0 P.T, |P.g t| ≤ K
  recoil : ∀ t ∈ Ioo 0 P.T, P.j t ∈ Icc 0 K

def Close (P : Track) (lam δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T, |P.g t - 3 * lam * P.C t| ≤ δ

structure Family {ι : Type*} (L : Filter ι) (p : ι → Track)
    (s lam K Tmax c d : ℝ) : Prop where
  strength : 0 < s
  grav : 0 < lam
  bound : 0 < K
  angle : c ∈ Ioo (0:ℝ) 1
  sine : 0 < d
  circle : c^2 + d^2 = 1
  tracks : ∀ᶠ i in L, Law (p i) s ∧ Control (p i) K ∧ (p i).T ≤ Tmax
  thin : Tendsto (fun i => (p i).ε) L (𝓝 0)
  cos_limit : Tendsto (fun i => (p i).C 0) L (𝓝 c)
  sin_limit : Tendsto (fun i => (p i).S 0) L (𝓝 d)
  close : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Close (p i) lam δ

lemma Close.mono {P : Track} {lam δ η : ℝ} (h : Close P lam δ) (le : δ ≤ η) :
    Close P lam η := fun t ht => (h t ht).trans le

end ThreeBody.Release.Oblique

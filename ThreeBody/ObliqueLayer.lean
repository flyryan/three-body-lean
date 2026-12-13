module

public import ThreeBody.ObliqueTimeCorrection

/-! # The layer of starting angles near a right angle -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- M is right inner mass minus left inner mass divided by the pair mass.
The initial gap points from left to right. -/
def Asymmetry (P : Track) (lam M δ : ℝ) : Prop :=
  ∀ t ∈ Ioo 0 P.T,
    |P.g t - 3*lam*P.C t - 3*lam*M/2 * (1 - 5*P.C t^2) * P.a t * P.ε| ≤ δ * P.ε

structure Layer {ι : Type*} (L : Filter ι) (p : ι → Track)
    (s lam K Tmax M v : ℝ) : Prop where
  strength : 0 < s
  grav : 0 < lam
  bound : 0 < K
  tracks : ∀ᶠ i in L, Law (p i) s ∧ Control (p i) K ∧ (p i).T ≤ Tmax
  thin : Tendsto (fun i => (p i).ε) L (𝓝 0)
  slope : Tendsto (fun i => (p i).C 0 / (p i).ε) L (𝓝 v)
  expansion : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Asymmetry (p i) lam M δ

/-- Angular momentum extended by zero at a possible binary. -/
def endpointSpin (P : Track) := if 0 < P.a P.T then P.H P.T else 0

lemma endpointSpin_binary (h : P.a P.T = 0) : endpointSpin P = 0 := by
  simp [endpointSpin,h]

lemma endpointSpin_regular (h : 0 < P.a P.T) : endpointSpin P = P.H P.T :=
  ite_eq_left h

end ThreeBody.Release.Oblique

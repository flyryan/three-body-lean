module

public import ThreeBody.RayFactors

/-! # Scalar hypotheses for the last ordinary frame of a flat release -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Cut
open ThreeBody.Uniform
variable {M : Masses} {x y a b c h r p v k T S t u : ℝ}

/-- Scaled velocities are taken in the time variable dτ = dt / r^(3/2).
The rate converts derivatives back to the clock used for the curve.
The last coordinate k is minus the logarithmic rate of the normalized
transverse displacement before the terminal time. -/
structure Track where
  r : ℝ → ℝ
  x : ℝ → ℝ
  p : ℝ → ℝ
  v : ℝ → ℝ
  rate : ℝ → ℝ
  k : ℝ → ℝ

def kinetic (M : Masses) (x p v : ℝ) := J M x*v^2-2*A M x*v*p+C M*p^2

def drift (M : Masses) (x p v : ℝ) := v/2 + 2*A M x*p/J M x

def restoring (M : Masses) (x p : ℝ) := B M x + 2*C M*p^2/J M x

def rhs (M : Masses) (x p v k : ℝ) :=
  k^2 + drift M x p v*k + restoring M x p

structure Regular (M : Masses) (h T : ℝ) (P : Track) : Prop where
  energy : 0 < h
  time : 0 < T
  rest : P.p 0 = 0
  still : P.v 0 = 0
  radius : ContinuousOn P.r (Icc 0 T)
  radial : ContinuousOn P.v (Icc 0 T)
  clock : ContinuousOn P.rate (Icc 0 T)
  tick : ∀ t ∈ Icc 0 T, 0 < P.rate t
  inside : ∀ t ∈ Icc 0 T, P.x t ∈ Ioo 0 1
  dx : ∀ t ∈ Icc 0 T, HasDerivAt P.x (P.rate t * P.p t) t
  dp : ∀ t ∈ Icc 0 T, HasDerivAt P.p
    (P.rate t * (W M (P.x t) + P.v t * P.p t/2)) t
  conserved : ∀ t ∈ Icc 0 T, kinetic M (P.x t) (P.p t) (P.v t) =
    2*M.total*(V M (P.x t)-h*P.r t)
  inward : ∀ t ∈ Icc 0 T, 0 ≤ J M (P.x t)*P.v t - A M (P.x t)*P.p t

structure Focus (M : Masses) (h T : ℝ) (P : Track) : Prop extends Regular M h T P where
  zero : P.k 0 = 0
  dk : ∀ t ∈ Ico 0 T, HasDerivAt P.k
    (P.rate t * rhs M (P.x t) (P.p t) (P.v t) (P.k t)) t
  stop : Tendsto P.k (𝓝[<] T) atTop

variable {P Q : Track}

namespace Regular
variable (H : Regular M h T P)
include H

lemma start : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr H.time.le

lemma finish : T ∈ Icc 0 T := right_mem_Icc.mpr H.time.le

lemma xc : ContinuousOn P.x (Icc 0 T) := fun t ht => (H.dx t ht).continuousAt.continuousWithinAt
lemma pc : ContinuousOn P.p (Icc 0 T) := fun t ht => (H.dp t ht).continuousAt.continuousWithinAt

lemma Wc : ContinuousOn (fun t => W M (P.x t)) (Icc 0 T) :=
  fun t ht => ((W_deriv M (H.inside t ht)).continuousAt.comp (H.dx t ht).continuousAt).continuousWithinAt

lemma Bc : ContinuousOn (fun t => B M (P.x t)) (Icc 0 T) :=
  fun t ht => ((B_deriv M (H.inside t ht)).continuousAt.comp (H.dx t ht).continuousAt).continuousWithinAt

lemma dWc : ContinuousOn (fun t => dW M (P.x t)) (Icc 0 T) := by
  have hg : ContinuousOn (fun t => g M (P.x t)) (Icc 0 T) := by
    intro t ht
    have hx := (H.dx t ht).continuousAt
    have h₁ := (H.inside t ht).1
    have h₂ := sub_pos.mpr (H.inside t ht).2
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := positivity)
  exact (H.Bc.const_mul 2).add (hg.const_mul 3)

end Regular

end ThreeBody.Release.Cut

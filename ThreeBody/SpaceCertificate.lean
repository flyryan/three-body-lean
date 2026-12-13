module

public import ThreeBody.SpaceExplicit

/-! # Finite strict tests to enclose positions at a requested physical time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

def stamp (v : Sphere) : ℝ := (v.2.2)⁻¹ * v.2.1

def projected (M : Masses) (v : Sphere) : Bodies E := pos M ((v.2.2)⁻¹ • v.1)

/-- All infinite-series hypotheses for a path. A certificate below only
looks at finitely many coefficients and does not mention the path. -/
structure DiskData (v : ℝ → Sphere) (a : ℕ → Sphere) : Prop where
  coeff : ∀ n, ‖a n‖ ≤ 3
  series : ∀ u : ℝ, |u| < 1 → HasSum (fun m => u^m • a m) (v u)
  positive : ∀ u : ℝ, |u| < 1 → 0 < (v u).2.2
  bounded : ∀ u : ℝ, |u| < 1 → ‖v u‖ ≤ 1
  clock : StrictMonoOn (fun u => stamp (v u)) (Ioo (-1) 1)

def partialState (a : ℕ → Sphere) (u : ℝ) (N : ℕ) :=
  ∑ m ∈ Finset.range N, u^m • a m

def edgeBound (l r : ℚ) : ℝ := max |(l:ℝ)| |(r:ℝ)|

def midArg (l r : ℚ) : ℝ := ((l:ℝ) + (r:ℝ))/2

def seriesRemainder (q : ℝ) (N : ℕ) : ℝ := 3 * q^N / (1-q)

def stateVariation (l r : ℚ) : ℝ := 3 * ((r:ℝ)-(l:ℝ))/(1-edgeBound l r)^2

def stateRadius (l r : ℚ) (N : ℕ) : ℝ :=
  seriesRemainder (edgeBound l r) N + stateVariation l r

def timeResidual (T : ℝ) (v : Sphere) : ℝ := v.2.1 - T * v.2.2

def midState (a : ℕ → Sphere) (l r : ℚ) (N : ℕ) : Sphere :=
  partialState a (midArg l r) N

def finiteEstimate (M : Masses) (a : ℕ → Sphere) (l r : ℚ) (N : ℕ) : Bodies E :=
  projected M (midState a l r N)

/-- A strict rational bracket and finite prefix. Tests are arranged to
avoid division by any approximated state coordinate. The physical data
may be exact reals. The endpoints alone are required to be rational. -/
structure Certificate (a : ℕ → Sphere) (T ε : ℝ) (l r : ℚ) (N : ℕ) : Prop where
  order : l < r
  inside : edgeBound l r < 1
  before : timeResidual T (partialState a l N) +
    (1+|T|) * seriesRemainder (edgeBound l r) N < 0
  after : (1+|T|) * seriesRemainder (edgeBound l r) N <
    timeResidual T (partialState a r N)
  small : stateRadius l r N < 1
  height : 2 * stateRadius l r N < (midState a l r N).2.2
  precise : 32 * stateRadius l r N < ε * (midState a l r N).2.2^3

lemma stamp_packed (p : Phase) (t : ℝ) : stamp (pack p t) = t := pack_time p t

lemma projected_packed (M : Masses) (p : Phase) (t : ℝ) :
    projected M (pack p t) = pos M p := congrArg (pos M) (pack_phase p t)

end ThreeBody.Space

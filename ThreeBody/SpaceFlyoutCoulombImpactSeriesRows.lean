module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesInverse

/-! # Scalar recurrence for the ten inner products -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
/-- Pairwise dot products of X,Y and their two Euler derivatives, then
the reciprocal cubes of the three normalized distances. -/
structure Rows where
  a : Coeff
  b : Coeff
  c : Coeff
  d : Coeff
  e : Coeff
  f : Coeff
  g : Coeff
  h : Coeff
  i : Coeff
  j : Coeff
  p : Coeff
  q : Coeff
  s : Coeff

namespace Rows
variable (v : Rows) (m : Constants)

def side (k : ℝ) (n : ℕ) :=
  v.c n + (2*k)*offset 2 v.b n + k^2*offset 4 v.a n

def coreF (n : ℕ) :=
  (constant 2 n-2*v.p n)+offset 6 (fun i =>
    (-9*m.h*m.k)*(m.b*v.s i+m.c*v.q i)) n

def tiltF :=
  offset 4 (fun i => (9*m.h)*(v.s i-v.q i))

def recoilF :=
  offset 8 (fun i => (9*m.g*m.b*m.c*m.k)*(v.s i-v.q i))

def outerF :=
  offset 6 (fun i => (-9*m.g)*(m.b*v.q i+m.c*v.s i))

end Rows

/-- Triangular identities in the signed cubic clock. The inverse
distances are eliminated by one differentiation of their algebraic law. -/
structure Equations (m : Constants) (v : Rows) : Prop where
  central : Reciprocal v.a v.p
  first : Reciprocal (v.side (m.c*m.k)) v.q
  second : Reciprocal (v.side (-m.b*m.k)) v.s
  ac : ∀ n : ℕ, n*v.a n=2*v.d n
  bc : ∀ n : ℕ, n*v.b n=v.e n+v.f n
  cc : ∀ n : ℕ, n*v.c n=2*v.g n
  dc : ∀ n : ℕ, n*v.d n=v.h n-v.d n+
    convolution (v.coreF m) v.a n+convolution (v.tiltF m) v.b n
  ec : ∀ n : ℕ, n*v.e n=v.i n-v.e n+
    convolution (v.coreF m) v.b n+convolution (v.tiltF m) v.c n
  fc : ∀ n : ℕ, n*v.f n=v.i n+3*v.f n+
    convolution (v.recoilF m) v.a n+convolution (v.outerF m) v.b n
  gc : ∀ n : ℕ, n*v.g n=v.j n+3*v.g n+
    convolution (v.recoilF m) v.b n+convolution (v.outerF m) v.c n
  hc : ∀ n : ℕ, n*v.h n=(-2)*v.h n+
    2*convolution (v.coreF m) v.d n+2*convolution (v.tiltF m) v.e n
  ic : ∀ n : ℕ, n*v.i n=2*v.i n+
    convolution (v.coreF m) v.f n+convolution (v.tiltF m) v.g n+
    convolution (v.recoilF m) v.d n+convolution (v.outerF m) v.e n
  jc : ∀ n : ℕ, n*v.j n=6*v.j n+
    2*convolution (v.recoilF m) v.f n+2*convolution (v.outerF m) v.g n

def rows (m : Constants) (X Y : ℝ → E) : Rows where
  a := term (fun u => ⟪X u,X u⟫)
  b := term (fun u => ⟪X u,Y u⟫)
  c := term (fun u => ⟪Y u,Y u⟫)
  d := term (fun u => ⟪X u,euler X u⟫)
  e := term (fun u => ⟪euler X u,Y u⟫)
  f := term (fun u => ⟪X u,euler Y u⟫)
  g := term (fun u => ⟪Y u,euler Y u⟫)
  h := term (fun u => ⟪euler X u,euler X u⟫)
  i := term (fun u => ⟪euler X u,euler Y u⟫)
  j := term (fun u => ⟪euler Y u,euler Y u⟫)
  p := term (inverseCube X)
  q := term (inverseCube (nearB m X Y))
  s := term (inverseCube (nearC m X Y))

lemma side_dot (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) (m : Constants) (k : ℝ) :
    Expands (fun u => ⟪Y u+(k*u^2) • X u,Y u+(k*u^2) • X u⟫)
      ((rows m X Y).side k) := by
  have h := ((expand_dot hy hy).add (((expand_dot hx hy).shift 2).scale (2*k))).add
    (((expand_dot hx hx).shift 4).scale (k^2))
  have hh : (fun u => ⟪Y u+(k*u^2) • X u,Y u+(k*u^2) • X u⟫) =
      (fun u => ⟪Y u,Y u⟫+2*k*(u^2*⟪X u,Y u⟫)+k^2*(u^4*⟪X u,X u⟫)) := by
    funext u
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (Y u) (X u)]
    ring
  rw [hh]
  exact h

lemma side_reg (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) (k : ℝ) :
    AnalyticAt ℝ (fun u => Y u+(k*u^2) • X u) 0 :=
  hy.add ((analyticAt_const (v:=k) |>.mul (analyticAt_id.pow 2)).smul hx)

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space

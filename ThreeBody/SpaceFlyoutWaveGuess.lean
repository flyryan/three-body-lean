module

public import ThreeBody.SpaceFlyoutWaveBranch

/-! # Producing candidates for the two exterior forces -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Jet
variable {C : Config} {a d : Jet}
/-- Untrusted Newton proposals. Every use of the result still requires
the full residual check, including any terms lost during this iteration. -/
def improve (C : Config) (B : Jet) : ℕ → Series
  | 0 => (rat 1).series
  | n+1 =>
    let V : Config := {C with order := min C.order (2^(n+1)-1)}
    let q := pure (improve C B n)
    let h := rat 3 - mul V B (sqr V q)
    (scale (1/2) (mul V q h)).series

def gravity (C : Config) (a : Jet) : Option Jet :=
  attempt C a (improve C (normSix C a) (C.order.log2+1))

lemma gravity_ok (ha : a.Holds C x b z)
    (hx : Region x p b) (hp : C.speed.Allows p) (hc : gravity C a = some d) :
    d.Holds C x b (pullC z) :=
  attempt_ok ha hx hp hc

def pos : Jet := scale (1/2) (left+right)
def vel (C : Config) := scale (-1/2) (mul C i (left-right))
def ratio (C : Config) := scale (1/2) (mul C distance (sqr C pos))
def radius (C : Config) := mul C pos.bar pos
def theta (C : Config) :=
  (spin - scale (3/2) (imagPart C (mul C pos.bar (vel C)))).cut
def phase (C : Config) := mul C (mul C (radius C) (theta C)) (sqr C distance)

variable (hx : Region x p b) (hp : C.speed.Allows p)
include hx hp

omit hx hp in
lemma pos_ok (C : Config) (x : State) (b : ℝ) : pos.Holds C x b x.u := by
  apply (((left_ok C x b).add (right_ok C x b)).scale (1/2)).revalue
  push_cast
  linear_combination x.restore_A

lemma vel_ok : (vel C).Holds C x b x.v := by
  apply (((i_ok C x b).mul ((left_ok C x b).sub (right_ok C x b)) hx hp).scale (-1/2)).revalue
  push_cast
  linear_combination x.restore_B

lemma ratio_ok : (ratio C).Holds C x b x.ratio := by
  apply (((distance_ok C x b).mul ((pos_ok C x b).sqr hx hp) hx hp).scale (1/2)).revalue
  rw [State.ratio];push_cast;ring

lemma radius_ok : (radius C).Holds C x b (x.ρ:ℂ) := by
  apply ((pos_ok C x b).bar.mul (pos_ok C x b) hx hp).revalue
  rw [Complex.conj_mul',State.ρ,Complex.ofReal_pow]

lemma theta_ok : (theta C).Holds C x b (x.θ:ℂ) := by
  have hi := ((pos_ok C x b).bar.mul (vel_ok hx hp) hx hp).imagPart hx hp
  apply ((spin_ok C x b).sub (hi.scale (3/2))).cut.revalue
  rw [State.θ];push_cast;ring

lemma phase_ok : (phase C).Holds C x b (x.ψ:ℂ) := by
  apply (((radius_ok hx hp).mul (theta_ok hx hp) hx hp).mul
    ((distance_ok C x b).sqr hx hp) hx hp).revalue
  rw [State.ψ];push_cast;rfl

end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space

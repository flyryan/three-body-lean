module

public import ThreeBody.SpaceFlyoutWaveDriving

/-! # Channels of the scaled time derivative -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
/-- Turning, scale, the four oscillator remainders and the two secular rates.
The rotation itself is diagonal. The speed channel divides by S, never by K. -/
inductive Axis
  | turn | work | left | right | barLeft | barRight | range | pace
  deriving Repr, BEq, Inhabited

noncomputable def deltaA (x : State) := x.du + Complex.I*x.dv
noncomputable def deltaB (x : State) := x.du - Complex.I*x.dv
noncomputable def shift (x : State) := -x.ρ*x.S*x.Z
noncomputable def rise (x : State) := x.ρ*(x.G + x.θ^2*x.Z^3)/x.S

noncomputable def Axis.rate (x : State) : Axis → ℂ
  | .turn => Complex.I
  | .work => x.χ
  | .left => deltaA x + Complex.I*x.A
  | .right => deltaB x - Complex.I*x.B
  | .barLeft => conj (deltaA x + Complex.I*x.A)
  | .barRight => conj (deltaB x - Complex.I*x.B)
  | .range => shift x
  | .pace => rise x

lemma shift_eq (x : State) : x.dZ = (2*x.χ + shift x)*x.Z := by
  rw [State.dZ,shift];ring

lemma rise_eq (h : 0 < x.S) : x.dS = (x.χ + rise x)*x.S := by
  rw [State.dS,rise,add_mul,div_mul_cancel₀ _ h.ne']

namespace Exterior
variable {C : Config} {g : Exterior}

def range (C : Config) : Jet :=
  -(Jet.mul C (Jet.mul C (Jet.radius C) Jet.speed) Jet.distance)

def pace (C : Config) (g : Exterior) : Jet :=
  let invS := Jet.ofMode {e := -1}
  let cube := Jet.mul C (Jet.sqr C Jet.distance) Jet.distance
  let a := Jet.mul C (Jet.sqr C (Jet.theta C)) cube
  Jet.mul C (Jet.mul C (Jet.radius C) invS) (g.G+a).cut

lemma range_ok (hx : Region x p b) (hp : C.speed.Allows p) :
    (range C).Holds C x b (shift x) := by
  have h := (Jet.radius_ok hx hp).mul (Jet.speed_ok C x b) hx hp
  apply (h.mul (Jet.distance_ok C x b) hx hp).neg.revalue
  rw [shift];push_cast;ring

lemma Valid.pace_ok (h : g.Valid C x b) (hx : Region x p b) (hp : C.speed.Allows p) :
    (pace C g).Holds C x b (rise x) := by
  have hu : (Jet.ofMode {e := -1}).Holds C x b ((x.S:ℂ)⁻¹) := by
    apply (Jet.ofMode_ok C x b _).revalue
    simp [Mode.val,Mode.sign]
  have hr := Jet.radius_ok hx hp
  have hz := Jet.distance_ok C x b
  have ht := Jet.theta_ok hx hp
  have hq := (ht.sqr hx hp).mul ((hz.sqr hx hp).mul hz hx hp) hx hp
  apply ((hr.mul hu hx hp).mul (h.radial.add hq).cut hx hp).revalue
  rw [rise];push_cast;ring

end Exterior

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutWaveGravity

/-! # Tidal work and torque as checked finite expressions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Exterior
variable {C : Config} {g : Exterior}

def work (C : Config) (g : Exterior) : Jet :=
  let uv := Jet.mul C Jet.pos (Jet.vel C)
  Jet.scale (1/2) (Jet.mul C uv.bar g.F).realPart

def torque (C : Config) (g : Exterior) : Jet :=
  let f := Jet.mul C (Jet.sqr C Jet.pos.bar) g.F
  Jet.mul C (Jet.radius C) (Jet.imagPart C f)

def posRate (C : Config) (g : Exterior) : Jet :=
  let J := Jet.mul C Jet.i (Jet.phase C)
  (Jet.vel C - Jet.mul C (work C g) Jet.pos - Jet.scale (1/2) (Jet.mul C J Jet.pos)).cut

def velRate (C : Config) (g : Exterior) : Jet :=
  let a := Jet.mul C (Jet.radius C) Jet.pos.bar
  let J := Jet.mul C Jet.i (Jet.phase C)
  (-Jet.pos + Jet.scale (1/2) (Jet.mul C a g.F) -
    Jet.scale (1/2) (Jet.mul C J (Jet.vel C))).cut

namespace Valid
variable (h : g.Valid C x b) (hx : Region x p b) (hp : C.speed.Allows p)
include h hx hp

lemma work_ok : (work C g).Holds C x b (x.χ:ℂ) := by
  have hu := Jet.pos_ok C x b
  have hv := Jet.vel_ok hx hp
  apply ((((hu.mul hv hx hp).bar.mul h.tide hx hp).realPart).scale (1/2)).revalue
  rw [State.χ];push_cast;ring

lemma torque_ok : (torque C g).Holds C x b (x.torque:ℂ) := by
  have hq := (Jet.pos_ok C x b).bar.sqr hx hp
  have ht := (hq.mul h.tide hx hp).imagPart hx hp
  apply ((Jet.radius_ok hx hp).mul ht hx hp).revalue
  rw [State.torque,Complex.ofReal_mul]

lemma pos_ok : (posRate C g).Holds C x b x.du := by
  have hu := Jet.pos_ok C x b
  have hv := Jet.vel_ok hx hp
  have hw := h.work_ok hx hp
  have hi := (Jet.i_ok C x b).mul (Jet.phase_ok hx hp) hx hp
  apply ((hv.sub (hw.mul hu hx hp)).sub ((hi.mul hu hx hp).scale (1/2))).cut.revalue
  rw [State.du];push_cast;ring

lemma vel_ok : (velRate C g).Holds C x b x.dv := by
  have hu := Jet.pos_ok C x b
  have hv := Jet.vel_ok hx hp
  have hc := ((Jet.radius_ok hx hp).mul hu.bar hx hp).mul h.tide hx hp
  have hi := (Jet.i_ok C x b).mul (Jet.phase_ok hx hp) hx hp
  apply ((hu.neg.add (hc.scale (1/2))).sub ((hi.mul hv hx hp).scale (1/2))).cut.revalue
  rw [State.dv];push_cast;ring

end Valid
end Exterior

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space

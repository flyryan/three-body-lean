module

public import ThreeBody.SpaceFlyoutWaveGuess

/-! # Certification of both perturbations in the normalized field -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
structure Exterior where
  F : Jet
  G : Jet

namespace Exterior
variable {C : Config} {E : Exterior}

def bundle (C : Config) (a d : Jet) : Exterior :=
  let dist2 := Jet.sqr C Jet.distance
  ⟨Jet.mul C dist2 (a-d).cut,
    Jet.scale (-3/2) (Jet.mul C dist2 (a+d).realPart)⟩

def construct (C : Config) : Option Exterior := do
  let g := Jet.ratio C
  let a ← Jet.gravity C (Jet.rat 1 - g)
  let d ← Jet.gravity C (Jet.rat 1 + g)
  return bundle C a d

structure Valid (E : Exterior) (C : Config) (x : State) (b : ℝ) : Prop where
  tide : E.F.Holds C x b x.F
  radial : E.G.Holds C x b x.G

lemma bundle_ok {a d : Jet} (hx : Region x p b) (hp : C.speed.Allows p)
    (ha : a.Holds C x b (pullC (1-x.ratio))) (hd : d.Holds C x b (pullC (1+x.ratio))) :
    (bundle C a d).Valid C x b := by
  have hh := (Jet.distance_ok C x b).sqr hx hp
  refine ⟨hh.mul (ha.sub hd).cut hx hp,?_⟩
  apply ((hh.mul (ha.add hd).realPart hx hp).scale (-3/2)).revalue
  rw [State.G];push_cast;ring

theorem construct_ok (hx : Region x p b) (hp : C.speed.Allows p)
    (he : construct C = some E) : E.Valid C x b := by
  have one : (Jet.rat 1).Holds C x b 1 := (Jet.rat_ok C x b 1).revalue (by simp)
  have hr := Jet.ratio_ok hx hp
  cases ha : Jet.gravity C (Jet.rat 1-Jet.ratio C) with
  | none => simp [construct,ha] at he
  | some a =>
    cases hd : Jet.gravity C (Jet.rat 1+Jet.ratio C) with
    | none => simp [construct,ha,hd] at he
    | some d =>
      have hE : bundle C a d = E := by simpa [construct,ha,hd] using he
      rw [←hE]
      exact bundle_ok hx hp (Jet.gravity_ok (one.sub hr) hx hp ha)
        (Jet.gravity_ok (one.add hr) hx hp hd)
end Exterior

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space

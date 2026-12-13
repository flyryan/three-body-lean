module

public import ThreeBody.SpatialEnergyInput

/-! # Constructing the regularized momenta from Cartesian velocities -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

noncomputable def phaseOf (p : Block Number) : Phase := (spinors p.1,spinors p.2)

lemma relateTriple (v : Triple Number) : RelTriple Value v (spinors v) :=
  ⟨relate4 _,relate4 _,relate4 _⟩

lemma relateBlock (p : Block Number) : RelBlock Value p (phaseOf p) :=
  ⟨relateTriple _,relateTriple _⟩

namespace System

variable (s : System)

def momentaOf (V : Trio) (u : Triple Number) (h : 0 < (perimeter u).val) : Trio :=
  let mean := memo3 (s.center V)
  let y := opposite (scaled s.b (diff3 V.2.1 mean))
  let z := scaled s.a (diff3 V.1 mean)
  let d := memo3 (scaled ((perimeter u).recip h)
    (sum3 (scaled (normSq u.2.1) y) (scaled (normSq u.2.2) z)))
  (diff3 origin d,diff3 y d,diff3 z d)

theorem momenta_ok (V : Trio) (u : Triple Number) (h : 0 < (perimeter u).val) :
    points (s.momentaOf V u h) = momenta s.physical (points V)
      (‖four u.1‖^2) (‖four u.2.1‖^2) (‖four u.2.2‖^2) := by
  simp only [momentaOf,memo3_eq,points,vec_diff3,vec_origin,vec_opposite,vec_scaled,vec_sum3,
    center_ok,Number.val_recip,perimeter,Number.val_plus,val_normSq]
  rfl

def make (V : Trio) (u : Triple Number) (h : 0 < (perimeter u).val) : Block Number :=
  let w := s.momentaOf V u h
  (u,memo4 (canonical u.1 w.1),memo4 (canonical u.2.1 w.2.1),memo4 (canonical u.2.2 w.2.2))

theorem make_ok (V : Trio) (u : Triple Number) (h : 0 < (perimeter u).val) :
    phaseOf (s.make V u h) = makePhase s.physical (points V)
      (four u.1) (four u.2.1) (four u.2.2) := by
  unfold makePhase
  rw [← s.momenta_ok V u h]
  simp only [make,memo4_eq,phaseOf,spinors,four_canonical,points]

def phase (X V : Trio) (h : Ordinary X) : Block Number :=
  s.make V (roots X h) (perimeter_pos X h)

theorem phase_ok (X V : Trio) (h : Ordinary X) :
    phaseOf (s.phase X V h) = prepare s.physical (points X) (points V) (charts X h) := by
  rw [phase,make_ok,prepare,← roots_value]
  rfl

end System

end ThreeBody.Space.Enclosures

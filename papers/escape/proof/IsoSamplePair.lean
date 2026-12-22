import IsoSampleForce

/-! Realize the abstract axis pair from a field sample of an actual Cartesian family. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


variable (w : Ruler.At m h 0 S φ) (a : Match m t S)
    (n : ∃ r∈S,area r≠0) (o : Fibre.Orbit m h φ F)
include w a n o

lemma give (j : Bool) :
    ∃ r, IsoAxes.Axis F (pos φ t j) (rate φ t j) r (φ (factor m t j)) := by
  have c:=norm w n t j
  obtain ⟨r,b⟩:=Symmetry.Gram.Coordinates.proportional (parallel w a j) c
  exact ⟨r,o.law,c,b,step o t j,force w a o j⟩

theorem realize :
    ∃ u v, IsoAxes.Pair (scalar φ) m.G (twin m t) (apex m t) F
      (pos φ t false) (pos φ t true) (rate φ t false) (rate φ t true)
      (base φ t) (side φ t) u v := by
  obtain ⟨u,b⟩:=give w a n o false
  obtain ⟨v,d⟩:=give w a n o true
  rw [projected,ite_eq_right (by decide : ¬false=true)] at b
  rw [projected,ite_eq_left rfl] at d
  exact ⟨u,v,b,d,o.real,m.hG,Axial.positive m (Axial.left t),Axial.positive m t,
    size φ t,span w a,Place.radius φ t,Place.radius φ (Axial.left t)⟩

end
end Three.IsoSample

import IsoJetsRoot

/-! Newtonian edge accelerations before evaluation in a finite Taylor quotient. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable (m : Data)

def term (u : Edge → ℝ) (e : Edge) : V Phase :=
  (sc m.G*sc (u e)*(invVar e)^3) • sides position e

def total (u : Edge → ℝ) := -(term m u .x+term m u .y+term m u .z)

lemma parts {u v : Edge → ℝ} (e : Edge) (h : u e*m.coupling e=m.G*v e) :
    m.forcePart u e=term m v e := by
  have g : MvPolynomial.C (m.weight e) = sc (m.coupling e)*(invVar e)^3 := by
    rw [Data.weight,map_mul,map_pow]
    rfl
  rw [Data.forcePart,g,←mul_assoc,←map_mul,h,map_mul,term,position_edge]

lemma both {u v : Edge → ℝ} (i : ∀ e,u e*m.coupling e=m.G*v e) :
    m.total u=total m v := by
  rw [Data.total,parts m _ (i _),parts m _ (i _),parts m _ (i _),total]

lemma east : sides (m.derivative ∘ velocity) .x=total m m.leftMass := by
  rw [←dif_sides m.law,speed_edge,m.force_left,both m m.cl_coupling]

lemma north : sides (m.derivative ∘ velocity) .y=total m m.rightMass := by
  rw [←dif_sides m.law,speed_edge,m.force_right,both m m.cr_coupling]

end
end Three.IsoJets

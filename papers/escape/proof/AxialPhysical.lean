import AxialForce

/-! Read the axes and their time derivatives at an ordinary snapshot. No
persistence assumption is needed for these first two identities. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

def line (t : Edge) (j : Bool) : V Phase :=
  axis t j position ×₃ axis t j velocity

lemma read_q (v : m.Valid r) : observe (relative r) ∘ position=r.1.pair := by
  funext i
  exact (applyQ v (MvPolynomial.X i)).trans (MvPolynomial.eval_X i)

lemma read_v (v : m.Valid r) : observe (relative r) ∘ velocity=r.2.pair := by
  funext i
  change sample r.1.pair r.2.pair (MvPolynomial.X i)=_
  rw [sample_eq (r.1.admissible.mpr v.1),at_X]

lemma read_a (v : m.Valid r) : observe (relative r) ∘ (m.derivative ∘ velocity)=
    (m.acceleration r.1).pair := by
  funext i
  change sample r.1.pair r.2.pair (m.derivative (MvPolynomial.X i))=_
  rw [sample_eq (r.1.admissible.mpr v.1),m.velocity_rate]

lemma read_T (v : m.Valid r) : observe (relative r) m.T=m.kinetic r.2 := by
  change sample r.1.pair r.2.pair m.T=_
  rw [sample_eq (r.1.admissible.mpr v.1),m.value_T _ v.2.2]

lemma line_read (v : m.Valid r) (t j) :
    observe (relative r) ∘ line t j=axis t j r.1.pair ×₃ axis t j r.2.pair := by
  rw [line,map_cross,hom,hom,read_q v,read_v v]

lemma line_rate (v : m.Valid r) (t j) :
    observe (relative r) ∘ (m.derivative ∘ line t j)=
      axis t j r.1.pair ×₃ axis t j (m.acceleration r.1).pair := by
  rw [line,dif_cross m.law,diff m.law,diff m.law,
    show m.derivative ∘ position=velocity from funext m.Dq,cross_self,zero_add,
    map_cross,hom,hom,read_q v,read_a v]

theorem Match.line_eq (v : Match m t S) (s : S ⊆ m.shell h 0) (j i) :
    line t j i∈equationsOf S ∧ m.derivative (line t j i)∈equationsOf S := by
  constructor
  · rintro _ ⟨r,k,rfl⟩
    exact congrFun ((line_read (s k).1 t j).trans (v.axes s k j)) i
  rintro _ ⟨r,k,rfl⟩
  exact congrFun ((line_rate (s k).1 t j).trans (v.accel k j)) i

end
end Three.Axial

import LineAxisRead

/-! The real gap forms evaluate to all three actual positive distances -/
namespace Three.LineAxis
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Collinear LineOrder Jacobi
variable {E : Type} [Field E] {g : Mix E} {f : Mix ℝ} {φ : Phase →+* E} {σ : Edge → ℝ} {F Z : E → E} {m : Data} {h : ℝ} {S : Set Snapshot}


variable [LinearOrder E] (d : Frame m h φ F g f σ)
include d

lemma Frame.edge (j : Edge) : φ ∘ edgeP j =
    (scalar φ (σ j) * φ (rootVar j)) • n φ := by
  have q : φ ∘ Axial.B j position = Axial.B j (φ ∘ position) :=
    Axial.hom φ j false position
  have t : φ (rootVar j) • Place.unit φ j = Axial.B j (φ ∘ position) :=
    Place.unnorm _ (Place.radius φ j)
  rw [d.same j,smul_smul,mul_comm] at t
  rw [←position_edge]
  exact q.trans t.symm

lemma Frame.readings (i : I) :
    g.dir i * left g φ + g.alt i * right g φ =
      scalar φ (σ (Mix.edge i)) * radius φ i := by
  have a := congrArg (fun y => n φ ⋆₃ y) ((g.edge_split φ i).symm.trans (d.edge _))
  change n φ ⋆₃ (g.dir i • X g φ + g.alt i • Y g φ) =
    n φ ⋆₃ ((scalar φ (σ (Mix.edge i)) * radius φ i) • n φ) at a
  rw [dot_add,dot_mul,dot_mul,dot_mul,norm,mul_one] at a
  exact a

theorem Frame.distance (i : I) :
    LineReal.gap (scalar φ) (left g φ) (right g φ) (normal f σ i) = radius φ i := by
  obtain ⟨l,r⟩ := projections d.mass σ i
  rw [LineReal.gap,l,r,mul_assoc,mul_assoc,←mul_add,d.readings,
    ←mul_assoc,coefficient d.sign,one_mul]

theorem Frame.positive (i : I) :
    0 < LineReal.gap (scalar φ) (left g φ) (right g φ) (normal f σ i) := by
  rw [d.distance]
  exact d.pos _

end
end Three.LineAxis

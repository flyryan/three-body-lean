import PhaseActualForce

/-! Determine the zero angular vector at the generic point, including collinear samples. -/
namespace Three.PhaseActual
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial IsoSample 
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


lemma four (j : IsoJets.Four t φ) :
    SpinAxis.Orth (pos φ t false) (rate φ t false) (pos φ t true) (rate φ t true) := by
  have read (Q U : Idx → Phase)
      (e : φ (axis t false Q ⋆₃ axis t true U)=0) :
      axis t false (φ ∘ Q) ⋆₃ axis t true (φ ∘ U)=0 := by
    rw [←Axial.hom,←Axial.hom,←map_dot]
    exact e
  exact ⟨read _ _ j.xy,read _ _ j.uy,read _ _ j.xv,read _ _ j.uv⟩

lemma both (w : Ruler.At m h ℓ S φ) (a : Match m t S) (e : ∃ r, r∈S)
    (p : pos φ t false ×₃ rate φ t false=0)
    (q : pos φ t true ×₃ rate φ t true=0) : ℓ=0 := by
  obtain ⟨r,i⟩:=e
  have j:=SpinAxis.angular (w.level i) a.mass
  have b : B t r.1.pair ×₃ B t r.2.pair=0:=SpinAxis.read_line w t false p r i
  have c : Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0:=SpinAxis.read_line w t true q r i
  rw [b,c,smul_zero,smul_zero,zero_add] at j
  exact (smul_eq_zero.mp j).resolve_left (mul_ne_zero two_ne_zero m.mass_pos.ne')

end
end Three.PhaseActual

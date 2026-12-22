import PhaseUpperFinal

/-! Aligned positions consist of one longitudinal and one transverse vector. -/
namespace Three.PhaseSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def frame (t : Edge) (j : Bool) (ℓ : V ℝ) (a : ℝ) (u : V ℝ) : Point :=
  if j then arrange t (ℓ ×₃ u) (a • ℓ) else arrange t (a • ℓ) (ℓ ×₃ u)

lemma coordinates (t : Edge) (j : Bool) (ℓ : V ℝ) (a : ℝ) (u : V ℝ) :
    Axial.axis t j (frame t j ℓ a u)=a • ℓ ∧
    Axial.axis t (!j) (frame t j ℓ a u)=ℓ ×₃ u := by
  cases j
  · exact base_alt t _ _
  exact (base_alt t _ _).symm

lemma fits (t : Edge) (j) (ℓ a u) : Aligned t j ℓ (frame t j ℓ a u) := by
  have z:=coordinates t j ℓ a u
  rw [Aligned,z.1,z.2,scaled_cross,cross_self,smul_zero,dot_cycle,cross_self,zero_dot]
  exact ⟨rfl,rfl⟩

lemma covers (l : ℓ≠0) (v : Aligned t j ℓ q) : ∃ a u,q=frame t j ℓ a u := by
  have n:=(Umbilic.pos l).ne'
  obtain ⟨a,b⟩:=Symmetry.Gram.Coordinates.proportional
    (show ℓ ×₃ Axial.axis t j q=0 by rw [cross_flip,v.1,neg_zero]) n
  let u:V ℝ:=(ℓ ⋆₃ ℓ)⁻¹ • (Axial.axis t (!j) q ×₃ ℓ)
  have z : ℓ ×₃ u=Axial.axis t (!j) q:=by
    unfold u
    rw [cross_scaled,double_cross,v.2,zero_smul,sub_zero,inv_smul_smul₀ n]
  have d:=coordinates t j ℓ a u
  have a0:=b.trans d.1.symm
  have a1:=z.symm.trans d.2.symm
  refine ⟨a,u,?_⟩
  cases j
  · exact unique (t:=t) a0 a1
  exact unique (t:=t) a1 a0

end
end Three.PhaseSpace

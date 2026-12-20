import RoundUmbilic

/-! The curvature and the normal have the same scalar correction under change of normalization. -/
namespace Three.Round
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H B C P N : Idx → E}
  {o : V E} {L I : E → E} {k : E}
variable (v : Sheet m g Q U A F Z o) (n : RadialNormal m g Q N o)
include v n


lemma coefficient (u : ∀ J, Delta g J → principal m g Q N k J)
    (d : Delta g D) (e : D ∘ N=k • (D ∘ Q)+a • N) : D k=a*k := by
  let K := bracket Z F
  let L := bracket Z K
  have p : Delta g K := v.vertical.br v.flow
  have q : Delta g L := v.vertical.br p
  obtain ⟨b,x⟩ := vector v n p (u _ p)
  obtain ⟨c,y⟩ := vector v n q (u _ q)
  have r := proportionality n d p e x
  have t := proportionality n d q e y
  rw [show K ∘ Q=Z ∘ U from v.toMotion.direction] at r
  rw [show L ∘ Q=Z ∘ (Z ∘ U) from second v] at t
  by_contra h
  have k₁ := sub_ne_zero.mpr h
  have k₂ : K k-b*k≠0 := by
    intro l
    exact (smul_ne_zero k₁ v.active) (r.trans (by rw [l,zero_smul]))
  have j : (D k-a*k) • (Z ∘ (Z ∘ U))=
      ((L k-c*k)/(K k-b*k)) • ((D k-a*k) • (Z ∘ U)) := by
    rw [t,r,smul_smul,div_mul_cancel₀ _ k₂]
  apply v.toMotion.independent ((L k-c*k)/(K k-b*k))
  apply smul_right_injective _ k₁
  dsimp only
  rw [smul_comm _ _ (Z ∘ U),j]

lemma constant (u : ∀ J, Delta g J → principal m g Q N k J)
    (d : Delta g D) (e : k≠0) :
    D ∘ (k⁻¹ • N-Q)=0 := by
  let C := k⁻¹ • N-Q
  have z : N=k • (C+Q) := by
    dsimp only [C]
    rw [sub_add_cancel,smul_inv_smul₀ e]
  obtain ⟨a,y⟩ := vector v n d (u _ d)
  have t := congrArg (fun X => D ∘ X) z
  change D ∘ N=D ∘ (k • (C+Q)) at t
  rw [y,coeffV d.law,coefficient v n u d y,addV d.law,z,mul_smul,smul_add k (D ∘ C)] at t
  have i : k • (D ∘ C)=0 := by
    rw [add_comm (k • (D ∘ Q)),←add_assoc] at t
    exact add_left_cancel (show a • (k • (C+Q))+0=_
      from by rw [add_zero];exact add_right_cancel t).symm
  exact (smul_eq_zero.mp i).resolve_left e

end
end Three.Round

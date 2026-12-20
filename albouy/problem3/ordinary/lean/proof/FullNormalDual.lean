import FullNormalGradient

/-! The mass pairing represents every linear functional uniquely. -/
namespace Three.FullNormal
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E}


def pairing (m : Data) (g : ℝ →+* E) :
    (Idx → E) →ₗ[E] ((Idx → E) →ₗ[E] E) where
  toFun N :=
    { toFun := Oval.weight m g N
      map_add' := right_add m g N
      map_smul' := fun a v => right_coeff m g N v a }
  map_add' := by
    intro n v
    apply LinearMap.ext
    intro x
    exact Oval.lin m g n v x
  map_smul' := by
    intro t v
    apply LinearMap.ext
    intro x
    exact Oval.coeff m g t v x

def differential (ψ : RealPhase.Data.Restriction.R →+* E)
    (f : RealPhase.Data.Restriction.R) : (Idx → E) →ₗ[E] E where
  toFun W := test ψ W f
  map_add' := by
    intro v w
    simp only [test,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro t v
    simp only [test,RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma dual (m : Data) (g : ℝ →+* E) : Function.Bijective (pairing m g) := by
  have j : Function.Injective (pairing m g) := by
    intro x y h
    have w : Oval.weight m g x (x-y)=Oval.weight m g y (x-y) :=
      congrArg (fun p => p (x-y)) h
    by_contra n
    exact (Oval.positive m g (sub_ne_zero.mpr n)).ne' (by rw [minus,w,sub_self])
  refine ⟨j,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp j⟩
  rw [Module.finrank_linearMap]
  simp

lemma represent (m : Data) (g : ℝ →+* E) (ψ : RealPhase.Data.Restriction.R →+* E)
    (f : RealPhase.Data.Restriction.R) : ∃ G, ∀ W, test ψ W f=Oval.weight m g G W := by
  obtain ⟨G,k⟩ := (dual m g).2 (differential ψ f)
  exact ⟨G,fun W => congrArg (fun p => p W) k.symm⟩

end
end Three.FullNormal

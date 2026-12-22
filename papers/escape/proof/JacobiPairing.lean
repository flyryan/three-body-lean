import JacobiRead

/-! Check zero angular momentum and the energy equation in the same
physical normalization as the Cartesian equations. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {φ : Phase →+* E} {h : ℝ} {g : Mix E} {F Z : E → E} {s : E}

namespace Source
variable (o : Source g m h φ F)
include o

lemma momenta :
    U g φ=g.a • (φ ∘ m.P₁)+g.c • (φ ∘ m.P₂) ∧ W g φ=g.b • (φ ∘ m.P₂) := by
  apply g.undo
  · rw [speed₁,m.ve_one,map_subv,smap,smap,smul_add,smul_smul,smul_smul,o.aa,o.ac,
      neg_smul,sub_eq_add_neg];rfl
  rw [speed₂,m.ve_two,map_subv,smap,smap,smul_add,smul_smul,smul_smul,smul_smul,
    mul_comm g.c g.a,o.ac,neg_smul,add_assoc,←add_smul,o.cc,add_comm,sub_eq_add_neg];rfl

lemma angular_eq :
    X g φ ×₃ (F ∘ X g φ)+Y g φ ×₃ (F ∘ Y g φ)=0 := by
  have t : g.a • X g φ=Fibre.first φ := g.left _
  have v : g.c • X g φ+g.b • Y g φ=Fibre.second φ := g.right _ _
  rw [o.rates.1,o.rates.2,o.momenta.1,o.momenta.2,cross_sum,cross_scaled,cross_scaled,
    cross_scaled,←scaled_cross,←scaled_cross,←scaled_cross,add_assoc,←sum_cross,t,v]
  exact o.angular

lemma kinetic_eq [CharZero E] :
    size (F ∘ X g φ) (F ∘ Y g φ)=2*φ m.T := by
  have t : g.a • U g φ=speed₁ φ := g.left _
  have v : g.c • U g φ+g.b • W g φ=speed₂ φ := g.right _ _
  rw [o.rates.1,o.rates.2,Fibre.kinetic,←t,←v,mul_dot,add_dot,mul_dot,mul_dot,
    ←dot_mul,←dot_mul,←dot_mul,←add_assoc,←dot_add,←o.momenta.1,←o.momenta.2]
  rfl

omit o in
lemma potential (s : E) : φ m.U=((read g m h φ s).model F).U := by
  have a (b c : domain) : (MvPolynomial.C (b+c):Phase)=MvPolynomial.C b+MvPolynomial.C c :=
    (MvPolynomial.C : domain →+* Phase).map_add' b c
  rw [Data.U,a,a,map_add,map_add,term,term,term];rfl

lemma energy_eq [CharZero E] (s : E) :
    size (F ∘ X g φ) (F ∘ Y g φ)=2*(scalar φ h+((read g m h φ s).model F).U) := by
  have t := o.energy
  rw [Data.H,map_sub] at t
  rw [o.kinetic_eq,←potential,eq_add_of_sub_eq t]

end Source
end
end Three.Jacobi

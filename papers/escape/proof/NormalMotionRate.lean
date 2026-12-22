import ProjectiveFinal

/-! The rate of turn of the triangle plane only requires the columns and the angular vector. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {A : Type} [CommRing A]


def turn (a b c : A) (l x y : V A) :=
  let r := l ⋆₃ x
  let s := l ⋆₃ y
  (c*r+b*s) • x+(a*s+b*r) • y

lemma kinematic (a b c : A) (l x y p q : V A) (g : l=x ×₃ p+y ×₃ q) :
    (x ×₃ y) ×₃ ((a • p-b • q) ×₃ y + x ×₃ (c • q-b • p))=turn a b c l x y := by
  have r : l ⋆₃ x=(x ×₃ y) ⋆₃ q := by
    rw [g,add_dot,cross_dot_l,zero_add,cycle_dot,cycle_dot q x y]
  have s : l ⋆₃ y= -((x ×₃ y) ⋆₃ p) := by
    rw [g,add_dot,cross_dot_l,add_zero,cycle_dot,cycle_dot p y x,cross_flip y x]
    simp only [dot3,Pi.neg_apply];ring
  let M := (a • p-b • q) ×₃ y + x ×₃ (c • q-b • p)
  have u : x ⋆₃ M=a*(l ⋆₃ y)+b*(l ⋆₃ x) := by
    rw [r,s,show M=(a • p-b • q) ×₃ y + x ×₃ (c • q-b • p) from rfl,dot_add,dot_comm x (_ ×₃ y),dot_comm x (x ×₃ _),cross_dot_l,
      add_zero,cycle_dot,cross_flip y x]
    have i := dot_sub (x ×₃ y) (a • p) (b • q)
    rw [dot_mul,dot_mul] at i
    simp only [dot3,Pi.neg_apply] at *
    linear_combination -i
  have v : y ⋆₃ M= -(c*(l ⋆₃ x)+b*(l ⋆₃ y)) := by
    rw [r,s,show M=(a • p-b • q) ×₃ y + x ×₃ (c • q-b • p) from rfl,dot_add,dot_comm y (_ ×₃ y),cross_dot_r,
      zero_add,dot_cycle,cross_flip y x]
    have i := dot_sub (x ×₃ y) (c • q) (b • p)
    rw [dot_mul,dot_mul] at i
    simp only [dot3,Pi.neg_apply] at *
    linear_combination -i
  change (x ×₃ y) ×₃ M=_
  rw [cross_double,dot_comm M x,dot_comm M y,u,v,neg_smul,sub_neg_eq_add,add_comm]
  rfl

lemma map_turn {B : Type} [CommRing B] (φ : A →+* B)
    (a b c : A) (l x y : V A) :
    φ ∘ turn a b c l x y=turn (φ a) (φ b) (φ c) (φ ∘ l) (φ ∘ x) (φ ∘ y) := by
  simp only [turn,map_dot,map_addv,smap,map_mul,map_add]

lemma scaling (a b c t : A) (l x y : V A) :
    turn a b c l (t • x) (t • y)=(t*t) • turn a b c l x y := by
  funext i
  simp only [turn,dot_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end Three.NormalMotion

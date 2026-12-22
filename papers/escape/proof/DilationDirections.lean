import DilationTangent

/-! Three force parameters serve as linear coordinates on the angular kernel. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}
variable {x y z p : V E}


def field (m : Data) (g : ℝ →+* E) (Q : Idx → E) (x : V E) :=
  Rigidity.pull m g (x ∘ Jacobi.index) Q

lemma image [LinearOrder E] [IsStrictOrderedRing E] (n : Ruler.x Q ×₃ Ruler.y Q≠0)
    (h : Sphere.spin m g Q U=0) : ∃ x, U=field m g Q x := by
  obtain ⟨f,l⟩ := represent n h
  let v : V E := ![f .x,f .y,f .z]
  refine ⟨v,?_⟩
  have i : v ∘ Jacobi.index=f := by funext e;cases e <;> rfl
  rw [l,field]
  exact congrArg (fun j => Rigidity.pull m g j Q) i.symm

lemma combination (m : Data) (g : ℝ →+* E) (Q : Idx → E) (a b : E) (x y : V E) :
    field m g Q (a • x+b • y)=a • field m g Q x+b • field m g Q y :=
  pull_pair m g _ _ _ _ Q

lemma hom (m : Data) (g : ℝ →+* E) (Q : Idx → E) (a : E) (x : V E) :
    field m g Q (a • x)=a • field m g Q x := by
  simpa only [zero_smul,add_zero] using combination m g Q a 0 x x

lemma linear (m : Data) (g : ℝ →+* E) (Q : Idx → E) (x y : V E) :
    field m g Q (x+y)=field m g Q x+field m g Q y := by
  simpa only [one_smul] using combination m g Q 1 1 x y

lemma cramer (x y z p : V E) :
    ((x ×₃ y) ⋆₃ z) • p =
      ((y ×₃ z) ⋆₃ p) • x+((z ×₃ x) ⋆₃ p) • y+((x ×₃ y) ⋆₃ p) • z := by
  funext i
  fin_cases i <;> simp [dot3,cross] <;> ring

lemma generate (n : (x ×₃ y) ⋆₃ z≠0)
    (u : Moves g Q (field m g Q x)) (v : Moves g Q (field m g Q y))
    (w : Moves g Q (field m g Q z)) (p : V E) :
    Moves g Q (field m g Q p) := by
  apply Moves.cancel _ n
  rw [←hom,cramer,linear,combination,hom]
  exact ((u.scale _).add (v.scale _)).add (w.scale _)

end
end Three.Dilation

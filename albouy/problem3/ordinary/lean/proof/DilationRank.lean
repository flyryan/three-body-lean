import DilationDirections

/-! A missing horizontal position change bounds all the others by a two-dimensional span. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y V₁ : Idx → E} {r f : Edge → E}


theorem pair (n : Ruler.x Q ×₃ Ruler.y Q≠0) (h : narrow m g Q)
    (lx : Sphere.spin m g Q X=0) (ly : Sphere.spin m g Q Y=0)
    (ux : Moves g Q X) (uy : Moves g Q Y) (k : X≠0) (b : ∀ a : E, Y≠a • X)
    (l : Sphere.spin m g Q W=0) (u : Moves g Q W) :
    ∃ a c : E, W=a • X+c • Y := by
  obtain ⟨x,rfl⟩ := image n lx
  obtain ⟨y,rfl⟩ := image n ly
  obtain ⟨z,rfl⟩ := image n l
  have o : (x ×₃ y) ⋆₃ z=0 := by
    by_contra t
    apply h
    intro v e
    obtain ⟨p,rfl⟩ := image n e
    exact generate t ux uy u p
  have r : x≠0 := by
    intro z
    apply k
    have i := hom m g Q 0 x
    rw [zero_smul,zero_smul] at i
    rw [z,i]
  have c : x ×₃ y≠0 := by
    intro w
    obtain ⟨a,v⟩ := Symmetry.Gram.Coordinates.proportional w (Umbilic.pos r).ne'
    exact b a (by rw [v,hom])
  obtain ⟨i,j,t⟩ := Jacobi.span o c
  refine ⟨i,j,?_⟩
  rw [sub_eq_iff_eq_add.mp (sub_eq_zero.mp t),combination,add_comm]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma radial_spin (m : Data) (g : ℝ →+* E) (Q : Idx → E) : Sphere.spin m g Q Q=0 := by
  simp only [Sphere.spin,Ruler.rot,cross_self,smul_zero,add_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma live (n : Ruler.x Q ×₃ Ruler.y Q≠0) : Q≠0 := by
  intro z
  apply n
  rw [z,show Ruler.x (0:Idx → E)=0 from rfl,zero_cross]

end
end Three.Dilation

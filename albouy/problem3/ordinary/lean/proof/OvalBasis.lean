import OvalRails

/-! Orthogonalize the two directions for the physical kinetic energy, without adjoining square roots. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {Z : E → E}
  {q u v w : Idx → E} {t : Edge}


variable {p : Bool → V E}

structure Basis (m : Data) (g : ℝ →+* E) (Z : E → E) (t : Edge) (p : Bool → V E)
    (u v : Idx → E) : Prop where
  left : Along t p u
  right : Along t p v
  fixedL : Z ∘ u=0
  fixedR : Z ∘ v=0
  nz : u≠0
  indep : ∀ c : E, v≠c • u
  orth : weight m g u v=0

theorem basis [LinearOrder E] [IsStrictOrderedRing E] (m : Data) (t : Edge)
    (d : Law Z) (l : ∀ r, Z (g r)=0) (f : ∀ j, Z ∘ p j=0) (n : ∀ j, p j≠0) :
    ∃ u v, Basis m g Z t p u v := by
  let u := rail t p false
  let v := rail t p true
  have a := railFixed t d f false
  have b := railFixed t d f true
  have x : u≠0 := by
    intro e
    apply n false
    have k := congrArg (Axial.axis t false) e
    simp only [show u=rail t p false from rfl,read_rail,↓reduceIte,zero_axis] at k
    exact k
  let c := -(weight m g v u/weight m g u u)
  have i : Z c=0 := by
    rw [show c=_ from rfl,d.neg,fixDiv d (fixed d l b a) (fixed d l a a),neg_zero]
  refine ⟨u,v+c • u,railIn t p false,?_,a,change d b a i,x,?_,?_⟩
  · simpa only [one_smul] using combine (a:=(1:E)) (b:=c) (railIn t p true) (railIn t p false)
  · intro z e
    apply n true
    have k := congrArg (Axial.axis t true) e
    simp only [Axial.add,Axial.scale,show v=rail t p true from rfl,show u=rail t p false
      from rfl,read_rail,Bool.true_eq_false,↓reduceIte,smul_zero,
      add_zero] at k
    exact k
  rw [sym,lin,coeff,show c=_ from rfl,neg_mul,div_mul_cancel₀ _ (positive m g x).ne',add_neg_cancel]

lemma Basis.nz₂ (b : Basis m g Z t p u v) : v≠0 :=
  fun a => b.indep 0 (a.trans (zero_smul _ _).symm)

lemma Basis.active [CharZero E] (b : Basis m g Z t p u v)
    (d : Law Z) (h : Along t p q) (n : Z ∘ q≠0) :
    ∃ a c, q=a • u+c • v ∧ (Z a≠0 ∨ Z c≠0) := by
  obtain ⟨a,c,i⟩ := Axial.span b.left b.right h b.nz b.indep
  refine ⟨a,c,i,?_⟩
  by_contra! l
  apply n
  rw [i]
  funext j
  change Z (a*u j+c*v j)=0
  rw [d.add,prodD d,prodD d,l.1,l.2,show Z (u j)=0 from congrFun b.fixedL j,
    show Z (v j)=0 from congrFun b.fixedR j]
  simp

end
end Three.Oval

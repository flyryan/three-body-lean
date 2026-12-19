import OvalBasis

/-! Algebraic saturation of the full kinetic ellipse for a two-dimensional velocity space defined over the fixed field. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {Z : E → E}
  {q u v w : Idx → E} {t : Edge}


open MvPolynomial
variable {p : Bool → V E}

lemma reflects {K : Subring E} {a b x y k l : E}
    (j : Joint K a x (b*b) (y*y)) (u : k∈K) (v : l∈K) :
    Pair K a b x y (a*k+b*l) (x*k+y*l) :=
  (Pair.mul j coord₁ (scalar u)).add (Pair.mul j coord₂ (scalar v))

theorem saturate [LinearOrder E] [IsStrictOrderedRing E]
    (d : Law Z) (l : ∀ r, Z (g r)=0) (a : Z ∘ q=0)
    (f : ∀ j, Z ∘ p j=0) (n : ∀ j, p j≠0)
    (z : Z ∘ u≠0) (k : Z (weight m g u u)=0)
    (i : Along t p u) (j : Along t p v) (e : weight m g v v=weight m g u u)
    (F : CartesianRing) (h : eval₂ g (Sum.elim u q) F=0) :
    eval₂ g (Sum.elim v q) F=0 := by
  obtain ⟨b,c,y⟩ := basis m t d l f n
  obtain ⟨x,w,r,o⟩ := y.active d i z
  obtain ⟨s,t',r'⟩ := Axial.span y.left y.right j y.nz y.indep
  have A : Ellipse Z (weight m g b b) (weight m g c c) (weight m g u u) x w s t' := by
    refine ⟨fixed d l y.fixedL y.fixedL,fixed d l y.fixedR y.fixedR,k,o,?_,?_⟩
    · rw [r,orthog m g b c x w y.orth]
    rw [←e,r',orthog m g b c s t' y.orth]
  refine A.transfer d (positive m g y.nz) (positive m g y.nz₂) l ?_ F h
  rintro b' (a'|a')
  · rw [Sum.elim_inl,Sum.elim_inl,r,r']
    exact reflects b' (congrFun y.fixedL a') (congrFun y.fixedR a')
  exact scalar (congrFun a a')

end
end Three.Oval

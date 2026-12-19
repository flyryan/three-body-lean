import PlaceBearing

/-! The isosceles symmetry and admissible directions survive a short straight displacement. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}

open Filter Topology


lemma arms (a : B t x ⋆₃ Axial.H t x=0) :
    dist x (Axial.left t)=dist x (Axial.right t) := by
  have i : dist x (Axial.left t)^2-dist x (Axial.right t)^2=0 := by
    rw [Axial.length,Axial.length]
    cases t <;> simp only [Axial.left,Axial.right,B,Axial.H,sides,add_dot,dot_add,dot_sub,
      dot_comm (x ∘ Sum.inr) (x ∘ Sum.inl)] at a ⊢
    · linear_combination -a
    · linear_combination -a
    linear_combination a
  have l (k : Edge) : 0≤dist x k := Real.sqrt_nonneg _
  nlinarith [l (Axial.left t),l (Axial.right t)]

lemma armShift (s : S ⊆ m.shell h 0) (g : Match m t S) (i : r∈S) (a : ℝ) :
    dist (r.1.pair+a • r.2.pair) (Axial.left t)=dist (r.1.pair+a • r.2.pair) (Axial.right t) := by
  obtain ⟨d,b,c,e⟩ := g.orthogonal s i
  apply arms
  have o (j) : Axial.axis t j (r.1.pair+a • r.2.pair)=
      Axial.axis t j r.1.pair+a • Axial.axis t j r.2.pair := by rw [Axial.add,Axial.scale]
  rw [show B t (_+_)=_ from o false,show Axial.H t (_+_)=_ from o true]
  change (B t _+a • B t _) ⋆₃ (Axial.H t _+a • Axial.H t _)=0
  simp only [add_dot,dot_add,mul_dot,dot_mul,d,b,c,e,mul_zero,add_zero]

lemma displace (x : Directions m h t S J) (i : r∈S) (a : ℝ) :
    J (bearing t r.1.pair) (Axial.H t (r.1.pair+a • r.2.pair)) := by
  obtain ⟨T,o,⟨p,l⟩,q,e⟩ := ((x.test r).mp i).route
  have y : Axial.H t (r.1.pair+a • r.2.pair)=Axial.H t r.1.pair+a • Axial.H t r.2.pair :=
    (Axial.add t true _ _).trans (congrArg (_+·) (Axial.scale a t true _))
  rw [y,l,e,smul_smul,←add_smul]
  exact x.cone _ _ o _

end
end Three.Place

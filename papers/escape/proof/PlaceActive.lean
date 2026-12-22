import PlaceBasis

/-! Both coordinates of an orthogonal kinetic ellipse are moved by each active vertical derivation. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {c : ℝ →+* E} {m : Data} {Z : E → E}
  {t : Edge} {p : Bool → V E} {u v : Idx → E}


lemma coordinates [LinearOrder E] [IsStrictOrderedRing E]
    (d : Delta c Z) (b : Basis m c Z t p u v)
    {q : Idx → E} (i : Along t p q) (x : Z ∘ q≠0) (s : Z (weight m c q q)=0) :
    ∃ α β : E, q=α • u+β • v ∧ α≠0 ∧ Z β≠0 := by
  obtain ⟨a,z,h,g⟩ := b.active d.law i x
  have w : weight m c u u*(a*a)+weight m c v v*(z*z)=weight m c q q := by
    rw [h,orthog m c u v a z b.orth]
  have y := fixed (m:=m) d.law d.fixed b.fixedL b.fixedL
  have r := fixed (m:=m) d.law d.fixed b.fixedR b.fixedR
  have j := Oval.first d.law (fixDiv d.law s r) (fixDiv d.law y r)
    (secondSq w (Oval.positive m c b.nz₂).ne') g
  rw [add_comm] at w
  refine ⟨a,z,h,fun f => j (by rw [f,d.law.zero]),?_⟩
  exact Oval.first d.law (fixDiv d.law s y) (fixDiv d.law r y)
    (secondSq w (Oval.positive m c b.nz).ne') g.symm

lemma Link.mapOrtho {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {g : ℝ →+* F} {a b : Idx → F} (k : Link c g) (m : Data)
    (h : k.vec u a) (j : k.vec v b) (l : a≠0) :
    k.vec (ortho m c u v) (ortho m g a b) :=
  k.sum j (k.scale (k.neg (k.div (k.weightMap m j h) (k.weightMap m h h)
    (Oval.positive m g l).ne')) h)

end
end Three.Place

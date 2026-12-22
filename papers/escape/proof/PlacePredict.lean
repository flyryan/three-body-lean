import PlaceFreedom

/-! The static description forces equal arm rates, tangency and velocity freedom. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}


lemma Test.armRates (i : Test m h t J r) :
    Radial.radial r (Axial.left t)=Radial.radial r (Axial.right t) := by
  obtain ⟨c,e⟩ := tilt_real (base_ne i.valid t) i.base
  have k : B t r.2.pair ⋆₃ Axial.H t r.1.pair+B t r.1.pair ⋆₃ Axial.H t r.2.pair=0 := by
    rw [e,mul_dot,bisector i.arms,mul_zero,i.right,add_zero]
  rw [Radial.radial,Radial.radial,←Axial.edge,←Axial.edge,←Axial.edge,←Axial.edge]
  rw [dot_comm (B _ r.2.pair)] at k
  cases t <;> simp only [Axial.left,Axial.right,B,Axial.H,sides,add_dot,dot_add,sub_dot,dot_sub] at k ⊢
  · linear_combination -k/2
  · linear_combination -k/2
  linear_combination k/2

lemma Directions.symmetry (d : Directions m h t S J)
    (a : twin m t=Jacobi.opposite m (Axial.right t)) : Match m t S :=
  ⟨a,fun _ l => ((d.test _).mp l).arms,fun _ l => ((d.test _).mp l).armRates⟩

lemma Directions.free (d : Directions m h t S J) (s : S ⊆ m.shell h 0)
    (p : (cartEquations S).IsPrime) (l : Match m t S) (b : ∃ r∈S, area r≠0) :
    ¬algebraicRates S := by
  obtain ⟨r,i,o⟩ := b
  obtain ⟨v,j,y⟩ := d.smaller i
  refine basicOpen s p (Stretch.axes ?_ s l) ⟨_,j,y⟩ (fun _ i => d.full i)
  exact ⟨r,i,o⟩

end
end Three.Place

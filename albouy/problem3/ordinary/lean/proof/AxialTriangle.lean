import AxialOne

/-! An isosceles family with a single independent position equation must contain a triangle. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}


lemma aligned (w : area r=0) (t) : B t r.1.pair ×₃ H t r.1.pair=0 := by
  have a : (r.1.pair ∘ Sum.inl) ×₃ (r.1.pair ∘ Sum.inr)=0 := w
  have b : (r.1.pair ∘ Sum.inr) ×₃ (r.1.pair ∘ Sum.inl)=0 := by
    rw [cross_flip,a,neg_zero]
  cases t <;> simp only [B,H,sides,cross_sum,sum_cross,cross_diff,
    cross_self,a,b,add_zero,sub_zero]

lemma plateau (a : Match m t S) (s : S ⊆ m.shell h 0) (i : r∈S) (w : area r=0) :
    H t r.1.pair=0 := by
  have n := (norm_positive (base_ne (s i).1 t)).ne'
  obtain ⟨c,b⟩ := Symmetry.Gram.Coordinates.proportional (aligned w t) n
  have l := bisector (a.dist r i)
  rw [b,dot_mul] at l
  rw [b,(mul_eq_zero.mp l).resolve_right n,zero_smul]

theorem triangle (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (a : Match m t S) (j : (positionEquations S).height=1) :
    ∃ r∈S, area r≠0 := by
  obtain ⟨r,i,w⟩ := altitude (Tilt.pos_prime s p) j t
  exact ⟨r,i,fun l => w (plateau a s i l)⟩

end
end Three.Axial

import AxialMomentum

/-! At zero angular momentum each axis has velocity parallel to itself.
We retain the cross-product identities even at a lineup. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}

lemma still {x y u w : V ℝ} {c d : ℝ} (p : 0<c) (q : 0<d) (k : x ⋆₃ y=0)
    (n : u ⋆₃ y+x ⋆₃ w=0) (l : c • (x ×₃ u)+d • (y ×₃ w)=0) :
    x ×₃ u=0 ∧ y ×₃ w=0 := by
  have j := congrArg (dot3 (x ×₃ u)) l
  rw [dot_add,dot_mul,dot_mul,dot_zero,Jacobi.lagrange x u y w,k,zero_mul,
    eq_neg_of_add_eq_zero_left n,zero_sub,mul_neg (x ⋆₃ w),neg_neg] at j
  have e : x ×₃ u=0 := by
    by_contra z
    exact (add_pos_of_pos_of_nonneg (mul_pos p (norm_positive z))
      (mul_nonneg q.le (mul_self_nonneg (x ⋆₃ w)))).ne' j
  rw [e,smul_zero,zero_add] at l
  exact ⟨e,(smul_eq_zero.mp l).resolve_left q.ne'⟩

theorem Match.axes (l : Match m t S) (s : S ⊆ m.shell h 0) (i : r∈S) (j) :
    axis t j r.1.pair ×₃ axis t j r.2.pair=0 := by
  have a := still (apos m t) (bpos m t) (bisector (l.dist r i))
    (change (l.rate r i)) (balance (s i) l.mass)
  cases j
  · exact a.1
  exact a.2

lemma Match.orthogonal (l : Match m t S) (s : S ⊆ m.shell h 0) (i : r∈S) :
    B t r.1.pair ⋆₃ H t r.1.pair=0 ∧ B t r.2.pair ⋆₃ H t r.1.pair=0 ∧
    B t r.1.pair ⋆₃ H t r.2.pair=0 ∧ B t r.2.pair ⋆₃ H t r.2.pair=0 := by
  have u : B t r.1.pair≠0 := by
    rw [B,edge]
    intro e
    have v := r.1.admissible.mpr (s i).1.1 t
    rw [RealPhase.dist,e,zero_dot,Real.sqrt_zero] at v
    exact v rfl
  obtain ⟨d,e⟩ := Symmetry.Gram.Coordinates.proportional (l.axes s i false)
    (norm_positive u).ne'
  change B t r.2.pair=d • B t r.1.pair at e
  have a := bisector (l.dist r i)
  have k := change (l.rate r i)
  rw [e,mul_dot,a,mul_zero,zero_add] at k
  rw [e,mul_dot,mul_dot,a,k,mul_zero]
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end Three.Axial

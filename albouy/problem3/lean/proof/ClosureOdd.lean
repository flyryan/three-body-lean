import ClosureEdge

/-! Every real axis belongs to an allowed plane for an equation of odd degree. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


lemma antipodal (a : F.IsHomogeneous d) (o : Odd d) (n : V ℝ) : eval (-n) F= -eval n F := by
  rw [←neg_one_smul ℝ n,a.eval_smul,o.neg_one_pow,neg_one_mul]

lemma odd_line (a : F.IsHomogeneous d) (o : Odd d) (z : e≠0) : admitted F e := by
  obtain ⟨x,k,f⟩ := perpendicular e
  by_cases u : eval x F=0
  · exact ⟨z,x,k,u,(dot_comm _ _).trans f⟩
  obtain ⟨y,w,b,g⟩ := common e x
  have i : ∃ v : V ℝ, v ⋆₃ e=0 ∧ y ⋆₃ v=0 ∧
      ((eval v F<0 ∧ 0≤eval y F) ∨ (0<eval v F ∧ eval y F≤0)) := by
    have l : (-x) ⋆₃ e=0 := by rw [←neg_one_smul ℝ x,mul_dot,f,mul_zero]
    have v : y ⋆₃ (-x)=0 := by rw [←neg_one_smul ℝ x,dot_mul,g,mul_zero]
    rcases lt_or_gt_of_ne u with t|t <;> rcases le_total 0 (eval y F) with s|s
    · exact ⟨x,f,g,Or.inl ⟨t,s⟩⟩
    · exact ⟨-x,l,v,Or.inr ⟨by rw [antipodal a o];exact neg_pos.mpr t,s⟩⟩
    · exact ⟨-x,l,v,Or.inl ⟨by rw [antipodal a o];exact neg_neg_of_pos t,s⟩⟩
    exact ⟨x,f,g,Or.inr ⟨t,s⟩⟩
  obtain ⟨v,i,j,r⟩ := i
  obtain ⟨t,k,h⟩ := Curve.root r
  refine ⟨z,_,?_,h,?_⟩
  · intro d
    have p : y ⋆₃ Curve.step v y t=0 := by rw [d,dot_zero]
    rw [Curve.step,dot_add,dot_mul,j,mul_zero,zero_add,dot_mul] at p
    exact mul_ne_zero k (norm_positive w).ne' p
  rw [dot_comm,Curve.step,add_dot,mul_dot,mul_dot,i,b,mul_zero,mul_zero,zero_add]

theorem odd_dense (j : r∈locus m h F) (a : F.IsHomogeneous d) (o : Odd d) :
    limit (locus m h F) r :=
  (edge j a).mpr (odd_line a o (sub_ne_zero.mpr j.1.1.1.2.1.symm))

end
end Three.Closure

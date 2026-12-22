import CurveProjection

/-! The quadratic test on normals corresponds to an exact inequality on the edge. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


lemma restriction (k : n≠0) (c : eval n bowl=0) (b : e ⋆₃ n=0) :
    e 2^2≤e 0^2+e 1^2 := by
  rw [value,sub_eq_zero] at c
  have z : 0<n 2^2 := by
    have u := norm_positive k
    unfold dot3 at u
    nlinarith
  apply le_of_mul_le_mul_right _ z
  have d : e 0*n 0+e 1*n 1= -(e 2*n 2) := eq_neg_of_add_eq_zero_left b
  calc
    _ = (e 0*n 0+e 1*n 1)^2 := by rw [d];ring
    _ ≤ (e 0^2+e 1^2)*(n 0^2+n 1^2) := by
      nlinarith only [_root_.sq_nonneg (e 0*n 1-e 1*n 0)]
    _ = _ := by rw [c]

lemma normal (k : e≠0) (b : e 2^2≤e 0^2+e 1^2) : admitted bowl e := by
  let r := e 0^2+e 1^2
  have a : 0<r := by
    have z := norm_positive k
    unfold dot3 at z
    unfold r
    nlinarith
  let t := Real.sqrt (r-e 2^2)
  have u : t^2=r-e 2^2 := Real.sq_sqrt (sub_nonneg.mpr b)
  let n : V ℝ := ![-e 2*e 0-e 1*t,-e 2*e 1+e 0*t,r]
  have v : n≠0 := fun l => a.ne' (congrFun l 2)
  refine ⟨k,n,v,?_,?_⟩
  · simp [value,n]
    unfold r at u ⊢
    linear_combination (e 0^2+e 1^2)*u
  simp [dot3,n,r]
  ring

theorem band (m : Data) (h : ℝ) :
    triangleEdges (locus m h bowl)={e | e≠0 ∧ e 2^2≤e 0^2+e 1^2} := by
  rw [(edge_image m h homogeneous).1]
  ext e
  change admitted bowl e ↔ _
  exact ⟨fun ⟨k,_,a,b,u⟩ => ⟨k,restriction a b u⟩,fun ⟨i,l⟩ => normal i l⟩

end
end Three.Curve

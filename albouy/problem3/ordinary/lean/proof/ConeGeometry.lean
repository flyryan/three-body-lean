import ConeFirst

/-! Generic nondegeneracy on the kinetic cone. The complex point
used to test a Gram determinant is a polynomial specialization only.
No such physical zero of the kinetic form is needed. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] (M : System R K)

lemma linear_on_cone (t : M.kin≠0) {p} (h : p≠0) (a : totalDegree p≤1) :
    cut M.kin p≠0 := by
  intro v
  have u := totalDegree_le_of_dvd_of_isDomain (cut_zero.mp v) h
  rw [hom_deg M.weight_kin t] at u
  omega

lemma entries_cut (t : M.kin≠0) (r e) : cut M.kin (M.B r e)≠0 :=
  M.linear_on_cone t (M.bn r e) (by simp [B])

lemma alpha_cut (t : M.kin≠0) (e) : cut M.kin (M.q e ⋆₃ M.vel e)≠0 :=
  M.linear_on_cone t (M.alpha_ne e) ((M.weight_q e).dot (M.weight_v e)).totalDegree_le

variable [CharZero K]
lemma beta_cut (t : M.kin≠0) (e) : cut M.kin (M.vel e ⋆₃ M.vel e)≠0 :=
  (M.edge_pencils e).1.nonzero M.weight_kin t
    (deg_dot (M.velocity e).degree (M.velocity e).degree)

lemma triple_cut (t : M.kin≠0) (e) :
    cut M.kin ((M.vel e ×₃ M.vel e.other) ⋆₃ M.q e)≠0 := by
  intro z
  obtain ⟨a,h⟩ := small_multiple M.weight_kin t
    (((M.weight_v e).wedge (M.weight_v e.other)).dot (M.weight_q e)).totalDegree_le (cut_zero.mp z)
  have w := congrArg (eval (offEdge e (unit 0))) h
  rw [map_dot,map_cross,M.off_vel,zero_cross,zero_dot,map_mul,M.off_eval,eval_C] at w
  have u : (unit 0 : V K) ⋆₃ unit 0=1 := by simp [dot3,unit]
  rw [u,mul_one] at w
  have k := (mul_eq_zero.mp w.symm).resolve_left (M.off_nz e)
  apply M.triple e
  rw [h,k,map_zero,mul_zero]

omit [CharZero K] in
lemma quad_extension {E : Type} [Field E] (j : K →+* E) (a : E) :
    eval₂Hom j (pack (unit 0) (a • unit 1)) M.kin =
      j (2:K)⁻¹ * (j M.det⁻¹ * (j (M.j+M.k)+j (M.i+M.j)*a^2)) := by
  rw [kin,map_mul,eval₂Hom_C,map_add,map_dot,map_dot,first,second]
  simp only [RealPhase.smap,map_addv,eval₂Hom_C]
  simp [Function.comp_apply,vel,left,right,pack,dot3,unit]
  ring_nf
  exact Or.inl trivial

omit [CharZero K] in
lemma gram_cut (e : Edge) : cut M.kin (det2 (M.vel e) (M.vel e.other))≠0 := by
  let E := AlgebraicClosure K
  let j := algebraMap K E
  have u := (map_ne_zero_iff j j.injective).mpr M.nij
  have v := (map_ne_zero_iff j j.injective).mpr M.njk
  obtain ⟨a,y⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(j (M.j+M.k))/j (M.i+M.j)) (show 0<2 by decide)
  have n : a^2≠0 := by rw [y];exact div_ne_zero (neg_ne_zero.mpr v) u
  let f := eval₂Hom j (pack (unit 0) (a • unit 1))
  have k : f M.kin=0 := by
    unfold f
    rw [M.quad_extension,y,mul_div_cancel₀ _ u,add_neg_cancel,mul_zero,mul_zero]
  intro z
  have b : f (det2 (M.vel e) (M.vel e.other))=0 := by
    obtain ⟨q,w⟩ := cut_zero.mp z
    rw [w,map_mul,k,zero_mul]
  apply n
  rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot] at b
  convert b using 1
  cases e <;> simp [f,Function.comp_apply,vel,Edge.other,left,right,pack,dot3,unit] <;> ring

#print axioms gram_cut
#print axioms triple_cut
end
end Three.System

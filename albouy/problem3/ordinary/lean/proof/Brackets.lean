import Variations
/-! Lie brackets calculated on generators. In the formulas W_e,
the argument is the relative position itself, so the derivatives
of that argument are included. -/
namespace Three.System
noncomputable section
variable {R K : Type*} [Field R] [Field K] [CharZero K] (M : System R K)
open MvPolynomial
lemma Q_zero (e p) : M.Q e 0 p=0 := by
  have u : M.Der (fun _ => 0) := by
    exact ⟨⟨by intros;simp,by intros;simp⟩,fun _ _ => rfl⟩
  have h := (M.position e 0).ext u (by intro;rw [M.Qq,smul_zero];rfl)
    (by intro;rw [M.Qv];rfl)
  exact congrFun h p

lemma V_zero (e p) : M.Vd e 0 p=0 := by
  have u : M.Der (fun _ => 0) :=
    ⟨⟨by intros;simp,by intros;simp⟩,fun _ _ => rfl⟩
  have h := (M.velocityDer e 0).ext u (by intro;rw [M.Vq];rfl)
    (by intro;rw [M.Vv,smul_zero];rfl)
  exact congrFun h p

lemma Q_scale (e) (a : V (Poly K)) (x : Poly K) (p) : M.Q e (x • a) p=x*M.Q e a p := by
  apply congrFun (show M.Q e (x • a) = (fun q => x*M.Q e a q) from ?_) p
  apply (M.position e _).ext ((M.position e _).mul _)
  · intro r
    rw [op_scale,M.Qq,M.Qq,smul_comm]
  · intro r;rw [op_scale,M.Qv,M.Qv,smul_zero]

lemma V_scale (e) (a : V (Poly K)) (x : Poly K) (p) : M.Vd e (x • a) p=x*M.Vd e a p := by
  apply congrFun (show M.Vd e (x • a) = (fun q => x*M.Vd e a q) from ?_) p
  apply (M.velocityDer e _).ext ((M.velocityDer e _).mul _)
  · intro r;rw [op_scale,M.Vq,M.Vq,smul_zero]
  · intro r;rw [op_scale,M.Vv,M.Vv,smul_comm]

lemma DQ (e a) : bracket M.D (M.Q e a)=M.Q e (M.D ∘ a) := by
  apply (M.streamDer.br (M.position e a)).ext (M.position e _)
  · intro r
    rw [br_vec,M.Qq,M.dq,M.Qv,M.Qq,dif_const_smul M.law (M.bc e r),sub_zero]
  · intro r
    rw [br_vec,M.Qv,M.dv,M.Qv,dif_zero M.law,dif_zero (M.position e a).law,sub_zero]

lemma DV (e a) : bracket M.D (M.Vd e a)=
    fun p => M.Vd e (M.D ∘ a) p - M.Q e a p := by
  apply (M.streamDer.br (M.velocityDer e a)).ext
    ((M.velocityDer e _).sub (M.position e a))
  · intro r
    rw [br_vec,M.Vq,M.dq,M.Vv,dif_zero M.law,op_sub,M.Vq,M.Qq]
  · intro r
    rw [br_vec,M.Vv,M.dv,dif_zero (M.velocityDer e a).law,op_sub,M.Vv,M.Qv,
      dif_const_smul M.law (M.bc e r)]

lemma SQ (r e a) : bracket (M.shear r) (M.Q e a)=M.Q e (M.shear r ∘ a) := by
  apply ((M.shearDer r).br (M.position e a)).ext (M.position e _)
  · intro f
    rw [br_vec,M.Qq,M.Sq,M.Qq,
      dif_const_smul (M.shearDer r).law ((M.shearDer r).B0 _ _),
      dif_const_smul (M.position e a).law ((M.position e a).B0 _ _),
      M.Qv,smul_zero,sub_zero]
  · intro f
    rw [br_vec,M.Qv,M.Sv,M.Qv,dif_zero (M.shearDer r).law,dif_zero (M.position e a).law,sub_zero]

lemma SV (r e a) : bracket (M.shear r) (M.Vd e a)=
    fun p => M.Vd e (M.shear r ∘ a) p - M.B e r*M.Q r a p := by
  apply ((M.shearDer r).br (M.velocityDer e a)).ext
    ((M.velocityDer e _).sub ((M.position r a).mul _))
  · intro f
    rw [br_vec,M.Vq,M.Sq,op_sub,op_scale,M.Vq,M.Qq,dif_zero (M.shearDer r).law,
      dif_const_smul (M.velocityDer e a).law ((M.velocityDer e a).B0 _ _),M.Vv,smul_comm]
  · intro f
    rw [br_vec,M.Vv,M.Sv,op_sub,op_scale,M.Vv,M.Qv,
      dif_const_smul (M.shearDer r).law ((M.shearDer r).B0 _ _),
      dif_zero (M.velocityDer e a).law,smul_zero]

end
end Three.System

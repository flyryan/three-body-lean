import Regular

/-! Polarizing the three position shears and controlling the first
two shear derivatives of W. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] (M : System R K)
  {G : Poly K}

lemma Bz (r) : M.B .z r=M.B .x r+M.B .y r := by
  rw [M.symmetric .z r,M.symmetric .x r,M.symmetric .y r]
  exact map_add _ _ _
lemma Br (e) : M.B e .z=M.B e .x+M.B e .y := map_add _ _ _

variable [CharZero K]

lemma Q_add (e a b p) : M.Q e (a+b) p=M.Q e a p+M.Q e b p := by
  suffices M.Q e (a+b)=(fun f => M.Q e a f+M.Q e b f) from congrFun this p
  apply (M.position e _).ext ((M.position e _).add (M.position e _))
  · intro r;rw [op_add,M.Qq,M.Qq,M.Qq,smul_add]
  · intro r;rw [op_add,M.Qv,M.Qv,M.Qv,zero_add]

lemma V_add (e a b p) : M.Vd e (a+b) p=M.Vd e a p+M.Vd e b p := by
  suffices M.Vd e (a+b)=(fun f => M.Vd e a f+M.Vd e b f) from congrFun this p
  apply (M.velocityDer e _).ext ((M.velocityDer e _).add (M.velocityDer e _))
  · intro r;rw [op_add,M.Vq,M.Vq,M.Vq,zero_add]
  · intro r;rw [op_add,M.Vv,M.Vv,M.Vv,smul_add]

lemma Qz (a p) : M.Q .z a p=M.Q .x a p+M.Q .y a p := by
  suffices M.Q .z a=(fun f => M.Q .x a f+M.Q .y a f) from congrFun this p
  apply (M.position .z _).ext ((M.position .x _).add (M.position .y _))
  · intro r;rw [op_add,M.Qq,M.Qq,M.Qq,M.Bz,add_smul]
  · intro r;rw [op_add,M.Qv,M.Qv,M.Qv,zero_add]

lemma Vz (a p) : M.Vd .z a p=M.Vd .x a p+M.Vd .y a p := by
  suffices M.Vd .z a=(fun f => M.Vd .x a f+M.Vd .y a f) from congrFun this p
  apply (M.velocityDer .z _).ext ((M.velocityDer .x _).add (M.velocityDer .y _))
  · intro r;rw [op_add,M.Vq,M.Vq,M.Vq,zero_add]
  · intro r;rw [op_add,M.Vv,M.Vv,M.Vv,M.Bz,add_smul]

lemma polar (h : ∀ e, M.shear e G=0) (r e) :
    M.Q r (M.vel e) G + M.Q e (M.vel r) G=0 := by
  have a : M.Q .x (M.vel .x) G=0 := h .x
  have b : M.Q .y (M.vel .y) G=0 := h .y
  have z : M.Q .z (M.vel .z) G=0 := h .z
  rw [M.vz,M.Qz,M.Q_add,M.Q_add,a,b,zero_add,add_zero] at z
  have zz := (add_comm _ _).trans z
  cases r <;> cases e <;> simp only [M.vz,M.Qz,M.Q_add,a,b,add_zero,zero_add,z,zz]

lemma sdW (h : ∀ e, M.shear e G=0) (d : M.D G=0) (r e) :
    M.shear r (M.D (M.W e G))=0 := by
  rw [M.dW d,(M.shearDer r).law.sub,M.sV (h r),M.sQ (h r),M.Sv,M.Sq,M.V_zero,
    M.Q_scale,M.symmetric e r]
  linear_combination -M.B r e * M.polar h r e

lemma commute (r e p) :
    M.shear r (M.shear e p)=M.shear e (M.shear r p) := by
  have eq := congrFun (M.SQ r e (M.vel e)) p
  rw [M.Sv,M.Q_zero,bracket] at eq
  exact sub_eq_zero.mp eq

lemma sdSelf (h : ∀ e, M.shear e G=0) (d : M.D G=0) (r e) :
    M.shear r (M.shear e (M.W e G))=0 := by
  rw [M.sSelf d (h e),prodD (M.shearDer r).law,(M.shearDer r).B0,M.sdW h d]
  ring

#print axioms sdW
end
end Three.System

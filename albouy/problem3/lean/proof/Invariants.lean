import Metric
/-! Kinetic energy and angular momentum and their differentials.
These are the physical center-of-mass quantities, in the two
consecutive-edge coordinates. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] (M : System R K) {Y : Poly K → Poly K}

def kin :=
  C (2:K)⁻¹*(M.vel .x ⋆₃ M.first (M.vel .x) (M.vel .y)+
    M.vel .y ⋆₃ M.second (M.vel .x) (M.vel .y))
def ang :=
  M.q .x ×₃ M.first (M.vel .x) (M.vel .y) +
    M.q .y ×₃ M.second (M.vel .x) (M.vel .y)

lemma combination (x : Edge → A K) (z : x .z=x .x+x .y) (e) :
    M.B e .x • M.first (x .x) (x .y) + M.B e .y • M.second (x .x) (x .y)=x e := by
  rw [M.symmetric e .x,M.symmetric e .y,M.invert x z]

lemma dkin [CharZero K] (y : M.Der Y) :
    Y M.kin=(Y ∘ M.vel .x) ⋆₃ M.first (M.vel .x) (M.vel .y) +
      (Y ∘ M.vel .y) ⋆₃ M.second (M.vel .x) (M.vel .y) := by
  have c : (2:K)⁻¹∈M.P.base :=
    base_inverse M.H (by rw [←M.H.base];exact ⟨2,map_ofNat _ _⟩)
  have k : (C (2:K)⁻¹:Poly K)*2=1 := by
    rw [←map_ofNat (C : K →+* Poly K) 2,←map_mul,inv_mul_cancel₀ (by norm_num : (2:K)≠0),map_one]
  rw [kin,prodD y.law,y.dc _ c,y.law.add,dif_dot y.law,dif_dot y.law,y.first,y.second]
  have s := M.symmetry (M.vel .x) (M.vel .y) (Y ∘ M.vel .x) (Y ∘ M.vel .y)
  linear_combination C (2:K)⁻¹*s +
    ((Y ∘ M.vel .x) ⋆₃ M.first (M.vel .x) (M.vel .y) +
      (Y ∘ M.vel .y) ⋆₃ M.second (M.vel .x) (M.vel .y))*k

lemma dang (y : M.Der Y) :
    Y ∘ M.ang=
      ((Y ∘ M.q .x) ×₃ M.first (M.vel .x) (M.vel .y)+
        (Y ∘ M.q .y) ×₃ M.second (M.vel .x) (M.vel .y))+
      (M.first (M.q .x) (M.q .y) ×₃ (Y ∘ M.vel .x)+
        M.second (M.q .x) (M.q .y) ×₃ (Y ∘ M.vel .y)) := by
  rw [ang,dif_add y.law,dif_cross y.law,dif_cross y.law,y.first,y.second,
    add_add_add_comm,M.cross_symmetry (M.q .x) (M.q .y)]

lemma Qkin [CharZero K] (e a) : M.Q e a M.kin=0 := by
  rw [M.dkin (M.position e a),M.Qv,M.Qv,zero_dot,zero_dot,zero_add]
lemma Vkin [CharZero K] (e a) : M.Vd e a M.kin=a ⋆₃ M.vel e := by
  rw [M.dkin (M.velocityDer e a),M.Vv,M.Vv,mul_dot,mul_dot,←dot_mul,←dot_mul,
    ←dot_add,M.combination M.vel M.vz]

lemma Qang (e a) : M.Q e a ∘ M.ang=a ×₃ M.vel e := by
  rw [M.dang (M.position e a),M.Qq,M.Qq,M.Qv,M.Qv,cross_zero,cross_zero,
    add_zero,add_zero,scaled_cross,scaled_cross,←cross_scaled,←cross_scaled,←cross_sum,
    M.combination M.vel M.vz]
lemma Vang (e a) : M.Vd e a ∘ M.ang=M.q e ×₃ a := by
  rw [M.dang (M.velocityDer e a),M.Vq,M.Vq,M.Vv,M.Vv,zero_cross,zero_cross,zero_add,zero_add,
    cross_scaled,cross_scaled,←scaled_cross,←scaled_cross,←sum_cross,
    M.combination M.q M.qz]

lemma stream_kin [CharZero K] : M.D M.kin=0 := by
  rw [M.dkin M.streamDer,M.dv,M.dv,zero_dot,zero_dot,zero_add]
lemma stream_ang : M.D ∘ M.ang=0 := by
  rw [M.dang M.streamDer,M.dv,M.dv,M.dq,M.dq,cross_zero,cross_zero,add_zero,add_zero,
    M.cross_cancel]
lemma conserve_ang (i) : M.flow (M.ang i)=0 := by
  have w (e) : M.W e (M.ang i)=0 := by
    have k : M.W e ∘ M.ang=0 := (M.Vang e _).trans (cross_self _)
    exact congrFun k i
  rw [M.force_weighted,show M.D (M.ang i)=0 from congrFun M.stream_ang i]
  simp only [F,w,mul_zero,zero_add,sub_zero]

#print axioms conserve_ang
end
end Three.System

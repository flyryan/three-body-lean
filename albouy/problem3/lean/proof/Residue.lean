import Perp
/-! The polynomial denominator identity evaluated on perpendicular
position shears. A nonzero quadratic factor cannot multiply a
polynomial to give an affine expression. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] [CharZero K]

lemma affine_divisor {S : Poly K → Poly K} (d : Law S)
    {q α β p W V : Poly K}
    (qa : S (S q)≠0) (qq : S (S (S q))=0) (za : S α=0) (zb : S β=0) (zv : S V=0)
    (zw : S (S W)=0) (na : α≠0) (nb : β≠0)
    (hp : inc K p∈(lineJet d (inc_inj K)).values)
    (eq : (q*β-α^2)*p=α*W-q*V) : β*W=α*V := by
  let J := lineJet d (inc_inj K)
  have j : Represents S (inc K) J := lineJet_rep d (inc_inj K)
  let Δ := q*β-α^2
  let b := β*p+V
  let c := α*(β*W-α*V)
  have m : Δ*b=c := by
    unfold Δ b c
    linear_combination β*eq
  have t : S (S Δ)≠0 := by
    unfold Δ
    simp only [sq,d.sub,prodD d,za,zb,mul_zero,zero_mul,add_zero,sub_zero]
    exact mul_ne_zero qa nb
  have u : S (S (S Δ))=0 → b=0 := by
    intro h
    have k : S (S c)=0 := by
      unfold c
      simp only [d.sub,prodD d,za,zv,zb,zw,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    have val : inc K b ∈ J.values := by
      rw [show b=β*p+V from rfl,map_add,map_mul]
      exact J.values.add_mem (J.values.mul_mem (J.atConstant (j.fixed zb)) hp)
        (J.atConstant (j.fixed zv))
    apply (map_eq_zero_iff (inc K) (inc_inj K)).mp
    apply J.low_product (j Δ) (j (S Δ)) (j.fixed h)
      ((map_ne_zero_iff _ (inc_inj K)).mpr t) val _ (j c) (j.fixed k)
    rw [←map_mul,m]
  have a : S (S (S Δ))=0 := by
    unfold Δ
    simp only [sq,d.sub,prodD d,za,zb,mul_zero,zero_mul,add_zero,sub_zero]
    rw [qq,zero_mul]
  rw [u a,mul_zero] at m
  exact sub_eq_zero.mp ((mul_eq_zero.mp m.symm).resolve_left na)

namespace System
variable (M : System R K) {G : Poly K}

omit [CharZero K] in
lemma Nlength (e r) : M.normal e r (M.normal e r (M.q e ⋆₃ M.q e))=
    2*((M.normal e r ∘ M.q e) ⋆₃ (M.normal e r ∘ M.q e)) := by
  have l := (M.normalDer e r).law
  rw [dif_sq l,prodD l,dif_two l,dif_dot l,M.NNq,dot_zero,add_zero,zero_mul,zero_add]

omit [CharZero K] in
lemma normal_pos (e r i) : M.normal e r (M.normal e r (M.P.pos i))=0 := by
  cases i with
  | inl i => exact congrFun (M.NNq e r .x) i
  | inr i => exact congrFun (M.NNq e r .y) i
omit [CharZero K] in
lemma normal_vel (e r i) : M.normal e r (X i)=0 := by
  cases i with
  | inl i => exact congrFun (M.Nvel e r .x) i
  | inr i => exact congrFun (M.Nvel e r .y) i

lemma transverse_test (h : ∀ t, M.Regular t G) (d : M.D G=0) (e) :
    (M.vel e ⋆₃ M.vel e)*M.W e G=(M.q e ⋆₃ M.vel e)*M.D (M.W e G) := by
  let r := e.other
  have s := M.normalDer e r
  have sh := fun e => (h e).1
  obtain ⟨p,hp,eq⟩ := (h e).2
  have a := M.H.on_lines (lineJet_rep s.law (inc_inj K)) s.dc
    (M.normal_pos e r) (M.normal_vel e r)
  apply affine_divisor s.law (q:=M.q e ⋆₃ M.q e) (p:=p) _ _ (M.Nalpha e r)
    (M.Ndot e r e e) (M.NdW sh d e r) (M.NNW sh d e r) (M.alpha_ne e)
    (M.v2_ne e) (a hp) eq
  · rw [M.Nlength]
    exact mul_ne_zero (by norm_num) (M.Nnorm e)
  · rw [M.Nlength,prodD s.law,dif_two s.law,dif_sq s.law,M.NNq,dot_zero];ring

lemma directional_test (h : ∀ t, M.Regular t G) (d : M.D G=0) (e r) :
    (M.vel e ⋆₃ M.vel e)*(M.Vd e (M.vel r) G - M.Q r (M.q e) G)=
    (M.vel e ⋆₃ M.vel r)*M.D (M.W e G) := by
  have v := congrArg (M.shear r) (M.transverse_test h d e)
  have l := (M.shearDer r).law
  rw [prodD l,prodD l,dif_sq l,M.Sv,dot_zero,dif_dot l,M.Sq,M.Sv,dot_zero,
    mul_dot,M.sW (h r).1,M.sdW (fun a => (h a).1) d r e,dot_comm (M.vel r)] at v
  apply mul_left_cancel₀ (M.bn r e)
  linear_combination v

#print axioms directional_test
end System
end
end Three

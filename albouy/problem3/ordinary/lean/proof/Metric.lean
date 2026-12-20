import Gradients

/-! The inverse mass matrix, its action on the two position and
velocity columns, and the expression of any Cartesian derivation in
the weighted directions. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] (M : System R K)
abbrev A (K : Type*) [Field K] := V (Poly K)

def first (x y : A K) : A K :=
  (C M.det⁻¹:Poly K) • ((C (M.j+M.k):Poly K) • x+(C M.j:Poly K) • y)
def second (x y : A K) : A K :=
  (C M.det⁻¹:Poly K) • ((C M.j:Poly K) • x+(C (M.i+M.j):Poly K) • y)

lemma inverse :
    (C M.det⁻¹:Poly K)*(C (M.i+M.j)*C (M.j+M.k)-C M.j*C M.j)=1 := by
  rw [←map_mul,←map_mul,←map_sub,show (M.i+M.j)*(M.j+M.k)-M.j*M.j=M.det by unfold det;ring,
    ←map_mul,inv_mul_cancel₀ M.det_nz,map_one]

lemma invert_x (x y : A K) :
    M.B .x .x • M.first x y + M.B .y .x • M.second x y=x := by
  funext i
  simp only [B,entry,lcol,first,second,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_neg]
  linear_combination x i * M.inverse
lemma invert_y (x y : A K) :
    M.B .x .y • M.first x y + M.B .y .y • M.second x y=y := by
  funext i
  simp only [B,entry,rcol,first,second,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_neg]
  linear_combination y i * M.inverse

lemma invert (x : Edge → A K) (xz : x .z=x .x+x .y) (e) :
    M.B .x e • M.first (x .x) (x .y) + M.B .y e • M.second (x .x) (x .y)=x e := by
  cases e
  · exact M.invert_x _ _
  · exact M.invert_y _ _
  · rw [xz,M.Br,M.Br,add_smul,add_smul,add_add_add_comm,M.invert_x,M.invert_y]

lemma symmetry (x y u w : A K) :
    x ⋆₃ M.first u w + y ⋆₃ M.second u w =
    u ⋆₃ M.first x y + w ⋆₃ M.second x y := by
  simp only [first,second,dot_mul,dot_add]
  rw [dot_comm x u,dot_comm y u,dot_comm x w,dot_comm y w]
  ring

lemma cross_symmetry (x y u w : A K) :
    x ×₃ M.first u w + y ×₃ M.second u w =
    M.first x y ×₃ u + M.second x y ×₃ w := by
  simp only [first,second,cross_scaled,cross_sum,scaled_cross,sum_cross]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma cross_cancel (x y : A K) : x ×₃ M.first x y + y ×₃ M.second x y=0 := by
  simp only [first,second,cross_scaled,cross_sum,cross_self,cross_flip y x,
    smul_zero,zero_add,add_zero,smul_neg,add_neg_cancel]

variable {M} {Y : Poly K → Poly K}
lemma Der.first (h : M.Der Y) (x y) :
    Y ∘ M.first x y=M.first (Y ∘ x) (Y ∘ y) := by
  unfold System.first
  rw [dif_const_smul h.law (h.dc _ (base_inverse M.H M.det_const)),dif_add h.law,
    dif_const_smul h.law (h.dc _ (M.P.base.add_mem M.jc M.kc)),
    dif_const_smul h.law (h.dc _ M.jc)]
lemma Der.second (h : M.Der Y) (x y) :
    Y ∘ M.second x y=M.second (Y ∘ x) (Y ∘ y) := by
  unfold System.second
  rw [dif_const_smul h.law (h.dc _ (base_inverse M.H M.det_const)),dif_add h.law,
    dif_const_smul h.law (h.dc _ M.jc),
    dif_const_smul h.law (h.dc _ (M.P.base.add_mem M.ic M.jc))]

theorem Der.resolve [CharZero K] (h : M.Der Y) :
    ∃ x y u w, Y=fun p =>
    (M.Q .x x p+M.Q .y y p)+(M.Vd .x u p+M.Vd .y w p) := by
  let q e := Y ∘ M.q e
  let v e := Y ∘ M.vel e
  have qz : q .z=q .x+q .y := by unfold q;rw [M.qz,dif_add h.law]
  have vz : v .z=v .x+v .y := by unfold v;rw [M.vz,dif_add h.law]
  refine ⟨M.first (q .x) (q .y),M.second (q .x) (q .y),
    M.first (v .x) (v .y),M.second (v .x) (v .y),?_⟩
  apply h.ext (((M.position _ _).add (M.position _ _)).add
    ((M.velocityDer _ _).add (M.velocityDer _ _)))
  · intro e
    rw [op_add,op_add,op_add,M.Qq,M.Qq,M.Vq,M.Vq,zero_add,add_zero]
    exact (M.invert q qz e).symm
  · intro e
    rw [op_add,op_add,op_add,M.Qv,M.Qv,M.Vv,M.Vv,zero_add,zero_add]
    exact (M.invert v vz e).symm

#print axioms Der.resolve
end
end Three.System

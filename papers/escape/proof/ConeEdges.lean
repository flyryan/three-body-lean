import ConePencil

/-! On the slice where one relative velocity vanishes, T reduces
to a nonzero scalar times an ordinary sum of three squares. -/
namespace Three
noncomputable section
open MvPolynomial RealPhase RealPhase.Data
variable {R K : Type} [Field R] [Field K]

def otherL (K : Type) [Field K] : Edge → K
  | .x => 0
  | .y => 1
  | .z => 1

def otherR (K : Type) [Field K] : Edge → K
  | .x => 1
  | .y => 0
  | .z => -1

def offEdge (e : Edge) (x : V K) := pack (otherL K e • x) (otherR K e • x)

lemma off_add (e : Edge) (x y : V K) : offEdge e x+offEdge e y=offEdge e (x+y) := by
  funext i
  cases i <;> simp [offEdge,pack,smul_add]

lemma off_neg (e : Edge) (x : V K) : -offEdge e x=offEdge e (-x) := by
  funext i
  cases i <;> simp [offEdge,pack]

lemma off_zero (e : Edge) : offEdge e (0 : V K)=0 := by
  funext i
  cases i <;> simp [offEdge,pack]

namespace System
variable (M : System R K)

lemma eval₁ (u w : V K) : eval (pack u w) ∘ M.vel .x=u := by
  funext i
  rw [Function.comp_apply,left_v,eval_X];rfl
lemma eval₂v (u w : V K) : eval (pack u w) ∘ M.vel .y=w := by
  funext i
  rw [Function.comp_apply,right_v,eval_X];rfl

lemma off_vel (e : Edge) (u : V K) : eval (offEdge e u) ∘ M.vel e=0 := by
  unfold offEdge
  cases e
  · rw [M.eval₁,otherL,zero_smul]
  · rw [M.eval₂v,otherR,zero_smul]
  · rw [M.vz,map_addv,M.eval₁,M.eval₂v,otherL,otherR,neg_smul,one_smul,add_neg_cancel]

def scalePair (a b : K) :=
  (2:K)⁻¹*M.det⁻¹*((M.j+M.k)*a^2+2*M.j*a*b+(M.i+M.j)*b^2)

def offScale (e : Edge) := M.scalePair (otherL K e) (otherR K e)
lemma off_nz [CharZero K] (e : Edge) : M.offScale e≠0 := by
  unfold offScale scalePair
  apply mul_ne_zero (mul_ne_zero (inv_ne_zero (two_ne_zero (α:=K))) (inv_ne_zero M.det_nz))
  cases e
  · simpa [otherL,otherR] using M.nij
  · simpa [otherL,otherR] using M.njk
  · rw [otherL,otherR]
    convert M.nik using 1
    ring

lemma eval_pair (x : V K) (a b : K) :
    eval (pack (a • x) (b • x)) M.kin=M.scalePair a b*(x ⋆₃ x) := by
  rw [kin,map_mul,eval_C,map_add,map_dot,map_dot,first,second]
  simp only [smap,map_addv,eval_C,M.eval₁,M.eval₂v,dot_mul,dot_add,mul_dot,scalePair]
  ring

lemma off_eval (e : Edge) (x : V K) :
    eval (offEdge e x) M.kin=M.offScale e*(x ⋆₃ x) :=
  M.eval_pair x _ _

lemma off_test [CharZero K] {q : Poly K} {e : Edge}
    (z : ∀ x, eval (offEdge e x) q=0) {c : K} (k : c≠0) :
    testDisc (q-M.kin*C c) (offEdge e (unit 0)) (offEdge e (unit 1)) (-(M.offScale e*c)) := by
  have form (x : V K) : eval (offEdge e x) (q-M.kin*C c)=-(M.offScale e*c)*(x ⋆₃ x) := by
    rw [map_sub,z,map_mul,M.off_eval,eval_C];ring
  refine ⟨neg_ne_zero.mpr (mul_ne_zero (M.off_nz e) k),?_,?_,?_,?_,?_,?_⟩
  · rw [←off_zero e,form,zero_dot,mul_zero]
  all_goals simp only [off_add,off_neg,form]; simp [dot3,unit]
  ring

lemma off_pencil [CharZero K] {q : Poly K} {e : Edge}
    (z : ∀ x, eval (offEdge e x) q=0) {a b : Idx → K} {k : K}
    (d : testDisc q a b k) : Pencil M.kin q := by
  intro c
  by_cases w : c=0
  · rw [w,map_zero,mul_zero,sub_zero];exact ⟨_,_,_,d⟩
  exact ⟨_,_,_,M.off_test z w⟩

lemma edge_pencils [CharZero K] (e : Edge) :
    Pencil M.kin (M.vel e ⋆₃ M.vel e) ∧ Pencil M.kin (discPoly (M.edge e) (M.vel e)) := by
  obtain ⟨a,b,k,u,v⟩ := tests (M.velocity e) (M.rho_sq e) (M.edge_nz e)
  refine ⟨M.off_pencil (e:=e) ?_ u,M.off_pencil (e:=e) ?_ v⟩
  · intro x;rw [map_dot,M.off_vel,zero_dot]
  · intro x;rw [eval_disc,M.off_vel,zero_dot,dot_zero];ring

#print axioms edge_pencils
end System
end
end Three

import Single

/-! Two consecutive relative positions and velocities, three edges.
The parameters i,j,k are the reciprocal masses. The symmetric matrix
of the force in these coordinates has rows (i+j,-j) and (-j,j+k).
The positive physical specialization is separated from the algebra. -/
namespace Three
noncomputable section
open MvPolynomial

inductive Edge where | x | y | z
deriving DecidableEq

structure System (R K : Type*) [Field R] [Field K] where
  P : Cover K
  H : Chart R K P
  D : Poly K → Poly K
  free : Free D P.x P.y
  dc : ∀ a∈P.base, D (C a)=0
  i : K
  j : K
  k : K
  ic : i ∈ P.base
  jc : j ∈ P.base
  kc : k ∈ P.base
  ni : i≠0
  nj : j≠0
  nk : k≠0
  nij : i+j≠0
  njk : j+k≠0
  nik : i+k≠0
  nd : i*j+i*k+j*k≠0
  κ : Edge → K
  coupling : ∀ e, κ e ∈ P.base
  active : ∀ e, κ e≠0

namespace System
variable {R K : Type*} [Field R] [Field K] (M : System R K)

def edge : Edge → V K
  | .x => M.P.x
  | .y => M.P.y
  | .z => M.P.x+M.P.y
def rho : Edge → K
  | .x => M.P.a
  | .y => M.P.b
  | .z => M.P.c
def q (e : Edge) := coeffs (M.edge e)
def vel (_M : System R K) : Edge → V (Poly K)
  | .x => left K
  | .y => right K
  | .z => left K+right K
def lcol : Edge → K
  | .x => M.i+M.j
  | .y => -M.j
  | .z => M.i
def rcol : Edge → K
  | .x => -M.j
  | .y => M.j+M.k
  | .z => M.k
def entry (r : Edge) : Edge → K
  | .x => M.lcol r
  | .y => M.rcol r
  | .z => M.lcol r+M.rcol r
def B (r e : Edge) : Poly K := C (M.entry r e)
def det : K := M.i*M.j+M.i*M.k+M.j*M.k

lemma law : Law M.D := M.free.rule
lemma dX (i : Idx) : M.D (X i)=0 := M.free.vel i
lemma qz : M.q .z=M.q .x+M.q .y := by
  funext i; simp [q,edge,coeffs]
lemma vz : M.vel .z=M.vel .x+M.vel .y := rfl
lemma left_q (i) : M.q .x i=M.P.pos (Sum.inl i) := rfl
lemma right_q (i) : M.q .y i=M.P.pos (Sum.inr i) := rfl
lemma left_v (i) : M.vel .x i=X (Sum.inl i) := rfl
lemma right_v (i) : M.vel .y i=X (Sum.inr i) := rfl
lemma rho_sq (e) : M.rho e*M.rho e=M.edge e ⋆₃ M.edge e := by
  cases e
  · exact M.P.ax
  · exact M.P.byy
  · exact M.P.cz
lemma edge_nz (e) : M.edge e ⋆₃ M.edge e≠0 := by
  cases e
  · exact M.P.nx
  · exact M.P.ny
  · exact M.P.nz
lemma rho_nz (e) : M.rho e≠0 :=
  left_ne_zero_of_mul ((M.rho_sq e).trans_ne (M.edge_nz e))
lemma length (e) : C (M.rho e)*C (M.rho e)=M.q e ⋆₃ M.q e := by
  rw [←map_mul,rho_sq,map_dot];rfl
lemma velocity (e) : Velocity (M.vel e) := by
  cases e
  · exact vel_left
  · exact vel_right
  · exact vel_sum
lemma dq (e) : M.D ∘ M.q e=M.vel e := by
  cases e
  · exact funext M.free.posX
  · exact funext M.free.posY
  · rw [M.qz,dif_add M.law,M.vz]
    exact congrArg₂ (·+·) (funext M.free.posX) (funext M.free.posY)
lemma dv (e) : M.D ∘ M.vel e=0 := by
  have a : M.D ∘ M.vel .x=0 := funext fun i => M.dX (Sum.inl i)
  have b : M.D ∘ M.vel .y=0 := funext fun i => M.dX (Sum.inr i)
  cases e
  · exact a
  · exact b
  · rw [M.vz,dif_add M.law,a,b,add_zero]

lemma lc (r) : M.lcol r∈M.P.base := by
  cases r
  · exact M.P.base.add_mem M.ic M.jc
  · exact M.P.base.neg_mem M.jc
  · exact M.ic
lemma rc (r) : M.rcol r∈M.P.base := by
  cases r
  · exact M.P.base.neg_mem M.jc
  · exact M.P.base.add_mem M.jc M.kc
  · exact M.kc
lemma ec (r e) : M.entry r e∈M.P.base := by
  cases e
  · exact M.lc r
  · exact M.rc r
  · exact M.P.base.add_mem (M.lc r) (M.rc r)
lemma bc (r e) : M.D (M.B r e)=0 := M.dc _ (M.ec r e)
lemma det_const : M.det ∈ M.P.base :=
  M.P.base.add_mem (M.P.base.add_mem (M.P.base.mul_mem M.ic M.jc)
    (M.P.base.mul_mem M.ic M.kc)) (M.P.base.mul_mem M.jc M.kc)
lemma det_nz : M.det≠0 := M.nd
lemma symmetric (r e) : M.B r e=M.B e r := by
  unfold B
  congr 1
  cases r <;> cases e <;> simp only [entry,lcol,rcol] <;> ring
lemma bn (r e) : M.B r e≠0 := by
  apply C_ne_zero.mpr
  cases r <;> cases e <;>
    simp [entry,lcol,rcol,M.nij,M.njk,M.ni,M.nk,M.nik,M.nj]

lemma qL (e) (i) : M.q e i∈M.H.L := by
  have a : M.q .x i∈M.H.L := M.H.pos (Sum.inl i)
  have b : M.q .y i∈M.H.L := M.H.pos (Sum.inr i)
  cases e
  · exact a
  · exact b
  · rw [M.qz,Pi.add_apply];exact M.H.L.add_mem a b
lemma vL (e) (i) : M.vel e i∈M.H.L := by
  have a : M.vel .x i∈M.H.L := M.H.vel (Sum.inl i)
  have b : M.vel .y i∈M.H.L := M.H.vel (Sum.inr i)
  cases e
  · exact a
  · exact b
  · rw [M.vz,Pi.add_apply];exact M.H.L.add_mem a b

end System
end
end Three

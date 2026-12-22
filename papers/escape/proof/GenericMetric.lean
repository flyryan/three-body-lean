import NullPlane

/-! The physical kinetic and angular polynomials after extending the
position field. No assumption on a particular physical triangle enters. -/
namespace Three
noncomputable section
open MvPolynomial
namespace System
open RealPhase RealPhase.Data
variable {R K E : Type} [Field R] [Field K] [Field E] (M : System R K) (k : K →+* E)

def frame : MassFrame E where
  a := k (M.i+M.j)
  b := -k M.j
  d := k (M.j+M.k)
  nondeg := by
    rw [neg_mul_neg,←map_mul,←map_mul,←map_sub,
      show (M.i+M.j)*(M.j+M.k)-M.j*M.j=M.det by rw [det];ring]
    exact (map_ne_zero_iff k k.injective).mpr M.det_nz

lemma frame_det : (M.frame k).det=k M.det := by
  change k (M.i+M.j)*k (M.j+M.k)-(-k M.j)*(-k M.j)=_
  rw [neg_mul_neg,←map_mul,←map_mul,←map_sub,det]
  congr 1
  ring

def readV (w : Vel E) := (eval w).comp (MvPolynomial.map k)
lemma rd_C (w : Vel E) (c) : readV k w (C c)=k c := by
  rw [readV,RingHom.comp_apply,map_C,eval_C]
lemma rd_X (w : Vel E) (i : Idx) : readV k w (X i)=w i := by
  rw [readV,RingHom.comp_apply,map_X,eval_X]

lemma rd_vel₁ (w : Vel E) : readV k w ∘ M.vel .x=xx w :=
  funext fun i => rd_X _ _ (.inl i)
lemma rd_vel₂ (w : Vel E) : readV k w ∘ M.vel .y=yy w :=
  funext fun i => rd_X _ _ (.inr i)
lemma rd_q (w : Vel E) (e) : readV k w ∘ M.q e=k ∘ M.edge e :=
  funext fun _ => rd_C _ _ _

lemma rd_first (w : Vel E) :
    readV k w ∘ M.first (M.vel .x) (M.vel .y)=(M.frame k).fst w := by
  rw [first,smap,map_addv,smap,smap,M.rd_vel₁,M.rd_vel₂,rd_C,rd_C,rd_C,
    MassFrame.fst,M.frame_det,map_inv₀,
    show -(M.frame k).b=k M.j from neg_neg _]
  rfl

lemma rd_second (w : Vel E) :
    readV k w ∘ M.second (M.vel .x) (M.vel .y)=(M.frame k).snd w := by
  rw [second,smap,map_addv,smap,smap,M.rd_vel₁,M.rd_vel₂,rd_C,rd_C,rd_C,
    MassFrame.snd,M.frame_det,map_inv₀,
    show -(M.frame k).b=k M.j from neg_neg _]
  rfl

def castT := MvPolynomial.map k M.kin
def castL := MvPolynomial.map k ∘ M.ang

lemma model [CharZero E] : (M.frame k).Represents
    (k ∘ M.edge .x) (k ∘ M.edge .y) (M.castT k) (M.castL k) := by
  refine ⟨M.weight_kin.map _,fun i => (M.weight_ang i).map _,?_,?_⟩
  · intro w
    change readV k w M.kin=_
    rw [kin,map_mul,rd_C,map_inv₀,map_ofNat,map_add,map_dot,map_dot,M.rd_vel₁,M.rd_vel₂,
      M.rd_first,M.rd_second]
    rfl
  · intro w
    change readV k w ∘ M.ang=_
    rw [ang,map_addv,map_cross,map_cross,M.rd_q,M.rd_q,M.rd_first,M.rd_second]
    rfl

end System

namespace RealPhase.Data
variable (m : Data) {E : Type} [Field E] (k : K →+* E)

lemma gram_position : det2 x y≠0 := by
  have r : det2 (left ℝ) (right ℝ)≠0 := by
    intro e
    let w : Vel ℝ := pack (unit 0) (unit 1)
    have t := congrArg (eval w) e
    rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot,map_zero,
      show eval w ∘ left ℝ=unit 0 from funext fun _ => eval_X _,
      show eval w ∘ right ℝ=unit 1 from funext fun _ => eval_X _] at t
    simp [unit,dot3] at t
  have j := (map_ne_zero_iff positions pos_inj).mpr r
  rw [det2,map_sub,map_mul,map_pow,map_dot,map_dot,map_dot] at j
  exact j

lemma generic_nx :
    (k ∘ m.system.edge .x) ⋆₃ (k ∘ m.system.edge .x)≠0 := by
  rw [←map_dot]
  exact (map_ne_zero_iff k k.injective).mpr (m.system.edge_nz _)

lemma generic_gram : det2 (k ∘ m.system.edge .x) (k ∘ m.system.edge .y)≠0 := by
  rw [det2,←map_dot,←map_dot,←map_dot,←map_mul,←map_pow,←map_sub]
  exact (map_ne_zero_iff k k.injective).mpr gram_position

def formsOver [CharZero E] : SpatialForms (m.system.castT k) (m.system.castL k) :=
  (m.system.model k).forms (m.generic_nx k) (m.generic_gram k)

lemma generic_regular [CharZero E] :
    RegularPair (m.system.castT k) ((m.system.castL k) ⋆₃ (m.system.castL k)) :=
  (m.formsOver k).regular

lemma regular_forms : RegularPair m.system.kin m.square := by
  have g := m.generic_regular (RingHom.id K)
  have i : MvPolynomial.map (RingHom.id K)=(RingHom.id (Poly K)) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [map_C];rfl
    · intro r;rw [map_X];rfl
  unfold System.castT System.castL at g
  rw [i] at g
  exact g
end RealPhase.Data
end
end Three

module

public import ThreeBody.Field

/-! # The same energy identity for smooth and singular forces -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {δ k : ℝ}
namespace Euler
variable (D : Euler ι)

lemma force_pair (δ k : ℝ) (x y u v : E) :
    ⟪(D.matrix δ k x y).X x y,u⟫ + ⟪(D.matrix δ k x y).Y x y,v⟫ =
      ∑ i, D.weight δ k x y i * ⟪x + D.z i • y,u + D.z i • v⟫ := by
  simp only [matrix,Form.X,Form.Y,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma single_deriv {x y : ℝ → E} {u v : E} {t : ℝ} (i : ι)
    (hr : 0 < D.distSq δ (x t) (y t) i)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => k*(D.c i / Real.sqrt (D.distSq δ (x s) (y s) i)))
      (-(D.weight δ k (x t) (y t) i * ⟪x t + D.z i • y t,u + D.z i • v⟫)) t := by
  have hd : HasDerivAt (fun s => D.distSq δ (x s) (y s) i)
      (2*⟪x t + D.z i • y t,u + D.z i • v⟫) t :=
    ((hx.add (hy.const_smul (D.z i))).norm_sq).const_add δ
  have hp := Real.sqrt_pos.mpr hr
  convert! ((hasDerivAt_const t (D.c i)).div (hd.sqrt hr.ne') hp.ne').const_mul k using 1
  unfold weight
  field_simp
  ring

lemma soft_deriv {x y : ℝ → E} {u v : E} {t : ℝ}
    (hr : ∀ i, 0 < D.distSq δ (x t) (y t) i)
    (hx : HasDerivAt x u t) (hy : HasDerivAt y v t) :
    HasDerivAt (fun s => k * D.soft δ (x s) (y s))
      (⟪-(D.matrix δ k (x t) (y t)).X (x t) (y t),u⟫ +
       ⟪-(D.matrix δ k (x t) (y t)).Y (x t) (y t),v⟫) t := by
  simpa only [soft,Finset.mul_sum,Finset.sum_neg_distrib,Finset.sum_fn,
    inner_neg_left,← neg_add,force_pair] using
    HasDerivAt.sum (u := Finset.univ) (fun i _ => D.single_deriv (k := k) i (hr i) hx hy)

end Euler

structure Dynamics (D : Euler ι) (δ k : ℝ) (P : Path E) (t : ℝ) : Prop where
  safe : ∀ i, 0 < D.distSq δ (P.x t) (P.y t) i
  dx : HasDerivAt P.x (P.v t) t
  dy : HasDerivAt P.y (P.w t) t
  dv : HasDerivAt P.v (-(D.matrix δ k (P.x t) (P.y t)).X (P.x t) (P.y t)) t
  dw : HasDerivAt P.w (-(D.matrix δ k (P.x t) (P.y t)).Y (P.x t) (P.y t)) t

namespace Dynamics
variable {D : Euler ι} {P : Path E} {t : ℝ}

lemma state (H : Dynamics D δ k P t) :
    HasDerivAt P.state (D.field δ k (P.state t)) t :=
  (H.dx.prodMk H.dy).prodMk (H.dv.prodMk H.dw)

lemma of_state (hr : ∀ i, 0 < D.distSq δ (P.x t) (P.y t) i)
    (hd : HasDerivAt P.state (D.field δ k (P.state t)) t) :
    Dynamics D δ k P t :=
  ⟨hr,hd.fst.fst,hd.fst.snd,hd.snd.fst,hd.snd.snd⟩

lemma energy (H : Dynamics D δ k P t) :
    HasDerivAt (fun s => P.energy2 s - 2*(k*D.soft δ (P.x s) (P.y s))) 0 t := by
  have hp := D.soft_deriv (k := k) H.safe H.dx H.dy
  convert! (H.dv.norm_sq.add H.dw.norm_sq).sub (hp.const_mul 2) using 1
  rw [real_inner_comm (P.v t),real_inner_comm (P.w t)]
  ring

end Dynamics

lemma regular_rank {D : Euler ι} {P : Path E} {t : ℝ}
    (hp : 0 < P.detGram t) : D.Regular (P.x t) (P.y t) := by
  intro i
  apply norm_pos_iff.mpr
  intro h
  have he := eq_neg_of_add_eq_zero_left h
  rw [Path.detGram,he,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    inner_neg_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at hp
  linarith only [hp]

end ThreeBody

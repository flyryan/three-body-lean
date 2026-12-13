module

public import ThreeBody.PairLimit

/-! # Pair measurements on a noncollinear Newtonian arc -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped RealInnerProductSpace Topology
namespace ThreeBody.Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q : Bodies E}

def offset (M : Masses) (Q : Bodies E) := shear (x Q) (y M Q)
def impulse (M : Masses) (Q V : Bodies E) := momentum (x Q) (y M Q) (x V)
def slope (M : Masses) (Q V : Bodies E) :=
  (‖y M Q‖^2+mass M*‖x Q‖^2)/area2 (x Q) (y M Q)*impulse M Q V
def torque (M : Masses) (Q : Bodies E) := force M Q * √(area2 (x Q) (y M Q))

lemma axes_deriv (M : Masses) (h : HasDerivAt q Q t) :
    HasDerivAt (fun t => x (q t)) (x Q) t ∧ HasDerivAt (fun t => y M (q t)) (y M Q) t := by
  have h₁ : HasDerivAt (fun s => (q s).1) Q.1 t := h.fst
  have h₂ : HasDerivAt (fun s => (q s).2.1) Q.2.1 t := h.snd.fst
  have h₃ : HasDerivAt (fun s => (q s).2.2) Q.2.2 t := h.snd.snd
  exact ⟨h₃.sub h₂,((h₁.sub h₂).const_smul _).sub ((h₃.sub h₂).const_smul _)⟩

structure Segment (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  positions : ContinuousOn q (Ico 0 T)
  velocities : ContinuousOn v (Ico 0 T)
  rank : ∀ t ∈ Ico 0 T, triangle (q t)
  speed : ∀ t ∈ Ioo 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ioo 0 T, HasDerivAt v (M.accel (q t)) t
  spin : ∀ t ∈ Ioo 0 T, ∀ u z, M.angular (q t) (v t) u z = 0

theorem of_fall (H : Fall M T q v) : Segment M T q v := by
  refine ⟨H.positions.mono Ico_subset_Icc_self,?_,H.rank,H.speed,H.newton,?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with h|h
    · subst t
      exact (continuousWithinAt_Ioi_iff_Ici.mp H.velocities).mono Ico_subset_Ici_self
    exact (H.newton t ⟨h,ht.2⟩).continuousAt.continuousWithinAt
  intro t ht u z
  obtain ⟨_,_,_,G,hq,hv⟩ := Sundman.of_direct (H.later (Ioo_subset_Ico_self ht))
  rw [← hq,← hv]
  exact G.zero_angular u z

namespace Segment
variable (H : Segment M T q v)
include H

theorem continuous :
    ContinuousOn (fun s => offset M (q s)) (Ico 0 T) ∧
    ContinuousOn (fun s => impulse M (q s) (v s)) (Ico 0 T) := by
  have hq := H.positions
  have hv := H.velocities
  have hx : ContinuousOn (fun s => x (q s)) (Ico 0 T) :=
    hq.snd.snd.sub hq.snd.fst
  have hy : ContinuousOn (fun s => y M (q s)) (Ico 0 T) :=
    ((hq.fst.sub hq.snd.fst).const_smul _).sub (hx.const_smul _)
  have hd : ContinuousOn (fun s => x (v s)) (Ico 0 T) :=
    hv.snd.snd.sub hv.snd.fst
  have ha := (((hx.norm.pow 2).mul (hy.norm.pow 2)).sub
    ((hx.inner (𝕜 := ℝ) hy).pow 2)).sqrt
  have hn (s : ℝ) (hs : s ∈ Ico 0 T) := (sqrt_pos.mpr (positive M (H.rank s hs))).ne'
  have hh := ((hx.norm.pow 2).mul (hd.inner (𝕜 := ℝ) hy)).sub
    ((hx.inner (𝕜 := ℝ) hy).mul (hd.inner (𝕜 := ℝ) hx))
  exact ⟨(hx.inner (𝕜 := ℝ) hy).div ha hn,hh.div ha hn⟩

theorem equations (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun s => offset M (q s)) (slope M (q t) (v t)) t ∧
    HasDerivAt (fun s => impulse M (q s) (v s)) (torque M (q t)) t := by
  have h := H.rank t (Ioo_subset_Ico_self ht)
  obtain ⟨A,B,C,hv,hw⟩ := resolved h (H.spin t ht)
  obtain ⟨dx,dy⟩ := axes_deriv M (H.speed t ht)
  have dv := (axes_deriv M (H.newton t ht)).1
  rw [accel] at dv
  exact ⟨shear_deriv (v := fun s => x (v s)) dx dy hv hw (positive M h),
    momentum_deriv (v := fun s => x (v s)) dx dy hv hw (positive M h) dv⟩

end Segment

end ThreeBody.Axis

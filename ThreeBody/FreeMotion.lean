module

public import ThreeBody.FreeTrial
public import ThreeBody.ReleaseTimer

/-! # Ordinary Newtonian motion from arbitrary initial velocities before alignment -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

open Sundman

/-- A noncollinear stretch of Newtonian motion. The right endpoint need
not be regular and no limiting position there is assumed. -/
structure Stretch (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rank : ∀ t ∈ Ico 0 T, triangle (q t)
  speed : ∀ t ∈ Ico 0 T, HasDerivAt q (v t) t
  newton : ∀ t ∈ Ico 0 T, HasDerivAt v (M.accel (q t)) t

def NoSpin (M : Masses) (Q V : Bodies E) := ∀ u z, M.angular Q V u z = 0

lemma Contact.stretch (H : Contact M T q v) : Stretch M T q v :=
  ⟨H.time,H.rank,H.speed,H.newton⟩

namespace Stretch
variable (H : Stretch M T q v)
include H

lemma start : (0:ℝ) ∈ Ico 0 T := left_mem_Ico.mpr H.time

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] H in
lemma earlier (ht : t ∈ Ico 0 T) : Icc 0 t ⊆ Ico 0 T :=
  fun _ hu => ⟨hu.1,hu.2.trans_lt ht.2⟩

lemma columns (h : M.Represents F) (ht : t ∈ Ico 0 T) :
    Dynamics F.frame 0 1 (massColumns F q v) t := by
  have hv := F.project_deriv (H.speed t ht)
  have ha := F.project_deriv (H.newton t ht)
  rw [M.project_accel h] at ha
  have hg := ordinary_triangle M (H.rank t ht)
  refine ⟨Variational.safe_zero (regular_columns F hg),hv.fst,hv.snd,?_,?_⟩
  · rw [F.frame.matrix_zero]
    exact ha.fst
  rw [F.frame.matrix_zero]
  exact ha.snd

theorem angular (ht : t ∈ Ico 0 T) (u z : E) :
    M.angular (q t) (v t) u z = M.angular (q 0) (v 0) u z := by
  obtain ⟨F,h⟩ := M.exists_euler
  have hd (a : ℝ) (ha : a ∈ Icc 0 t) := (H.columns h (earlier ht ha)).angular u z
  rw [Masses.angular_eq h q v u z t,Masses.angular_eq h q v u z 0]
  exact constant_of_has_deriv_right_zero (f := spin (massColumns F q v) u z)
    (a := 0) (b := t) (fun a ha => (hd a ha).continuousAt.continuousWithinAt)
    (fun a ha => (hd a (Ico_subset_Icc_self ha)).hasDerivWithinAt) t (right_mem_Icc.mpr ht.1)

theorem energy (ht : t ∈ Ico 0 T) :
    M.energyOf (q t) (v t) = M.energyOf (q 0) (v 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivAt (fun u => M.energyOf (q u) (v u)) 0 s := by
    have hv := ((H.columns h (earlier ht hs)).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards with u
    rw [M.energy_eq h,launchEnergy]
    simp only [Path.energy2,massColumns]
    ring
  exact constant_of_has_deriv_right_zero (f := fun u => M.energyOf (q u) (v u))
    (a := 0) (b := t) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t (right_mem_Icc.mpr ht.1)

variable (hs : NoSpin M (q 0) (v 0))
include hs

theorem segment : Axis.Segment M T q v :=
  ⟨fun t ht => (H.speed t ht).continuousAt.continuousWithinAt,
    fun t ht => (H.newton t ht).continuousAt.continuousWithinAt,H.rank,
    fun t ht => H.speed t (Ioo_subset_Ico_self ht),fun t ht => H.newton t (Ioo_subset_Ico_self ht),
    fun _ ht u z => (H.angular (Ioo_subset_Ico_self ht) u z).trans (hs u z)⟩

theorem fan (h : M.Represents F) : Fan F.frame 0 1 T (massColumns F q v) := by
  refine ⟨one_pos,fun _ ht => H.columns h (Ioo_subset_Ico_self ht),
    fun u hu => (F.triangle_iff _).mpr (H.rank u (Ioo_subset_Ico_self hu)),?_⟩
  intro u hu x y
  rw [← Masses.angular_eq h]
  exact (H.angular (Ioo_subset_Ico_self hu) x y).trans (hs x y)

end Stretch

end ThreeBody.Release

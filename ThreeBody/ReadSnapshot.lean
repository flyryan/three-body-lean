module

public import ThreeBody.SampleInverse

/-! # The range and its inverse on all noncollinear observations -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace Family
variable (P : Family E M h)

open Hill
variable [ProperSpace E]

theorem reachable_iff (hh : 0 < h) (hg : genuine E s) :
    s ∈ range P.sample ↔ h ≤ Hill.potential M s := by
  constructor
  · rintro ⟨x,rfl⟩
    rcases (P.clock_mem x).1.eq_or_lt with ht|ht
    · rw [sample,← ht,P.data,(real_data _).2]
    exact (P.gain_of_sample hh hg ht).le
  intro hu
  rcases hu.eq_or_lt with he|he
  · obtain ⟨Q,hq,hb⟩ := hg
    have hz : M.binding Q = h := by
      change Hill.potential M (distances Q) = h
      rw [hb,he]
    exact ⟨(⟨s,Q,hq,hz,hb⟩,0),P.sample_start _⟩
  obtain ⟨Q,hq,_⟩ := (show genuine E s from hg)
  obtain ⟨A⟩ := axes_of_triangle hq
  let Y : Domain E M h := ⟨normalize M h s,normalized hh hg⟩
  let I := inertia M s
  have hi := inertia_pos M (hg.ordinary M)
  have hy : I < inertia M Y.val := by
    change I < inertia M ((Hill.potential M s / h) • s)
    rw [scaled_inertia]
    exact lt_mul_of_one_lt_left hi (one_lt_pow₀ ((one_lt_div hh).mpr he) (by norm_num))
  obtain ⟨X,hX⟩ := P.shape_onto A hh hi Y
  have ha := (P.shape_iff hh I X).mp (by rw [hX];exact hy)
  have hw := (P.shape_moving hh I X ha).2
  rw [hX] at hw
  exact ⟨(X.val,P.selected hh I X.val),hw.symm.trans (restore M hh (hg.ordinary M))⟩

/-- A default is required only for inputs outside the attainable set. -/
def read (A : Axes E) (hh : 0 < h) (s : Triple) : Domain E M h × unitInterval := by
  classical
  exact if hs : s ∈ range P.sample then Classical.choose hs else
    (A.chart M hh Axes.equiParam,0)

omit [ProperSpace E] in
theorem read_spec (A : Axes E) (hh : 0 < h) (ha : s ∈ range P.sample) :
    P.sample (P.read A hh s) = s := by
  rw [read,dite_eq_left ha]
  exact Classical.choose_spec ha

omit [ProperSpace E] in
theorem read_unique (A : Axes E) (hh : 0 < h) (x : Domain E M h × unitInterval) :
    P.read A hh (P.sample x) = x :=
  P.sample_injective hh (P.read_spec A hh (mem_range_self x))

theorem read_continuous (A : Axes E) (hh : 0 < h) (hg : genuine E s)
    (hs : h ≤ Hill.potential M s) :
    ContinuousWithinAt (P.read A hh) (range P.sample) s := by
  have he := P.read_spec A hh ((P.reachable_iff hh hg).mpr hs)
  apply P.sample_inverse hh (x := P.read A hh s) (by rwa [he])
  rw [he]
  apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (P.read_spec A hh hz).symm

theorem duration_zero (A : Axes E) (hh : 0 < h) (hg : genuine E s)
    (hs : h = Hill.potential M s) : P.clock (P.read A hh s) = 0 := by
  have he := P.read_spec A hh ((P.reachable_iff hh hg).mpr hs.le)
  exact P.initial_of_sample hh (by rwa [he]) (by rw [he,hs])

end Family

end Slice

end ThreeBody.Release

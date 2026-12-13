module

public import ThreeBody.InteriorUnique

/-! # One to one correspondence between a fall observed at any stage and its three lengths -/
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

open Hill Binary
variable {x y : Domain E M h × unitInterval}

lemma rank_of_sample (hg : genuine E (P.sample x)) : P.clock x < P.T x.1 := by
  apply lt_of_le_of_ne (P.clock_mem x).2
  intro he
  have hp := hg.area
  rw [sample,he] at hp
  exact (line_iff _).mp (P.path _).line ((real_iff _).mp hp)

lemma gain_of_sample (hh : 0 < h) (hg : genuine E (P.sample x))
    (ht : 0 < P.clock x) : h < Hill.potential M (P.sample x) := by
  have hz := Spread.uniform_gain (P.path x.1).toContact hh (P.energy x.1) ⟨ht,P.rank_of_sample hg⟩
  have hk := Sundman.kappa_pos M
  apply lt_of_pow_lt_pow_left₀ 2 (potential_pos M (hg.ordinary M)).le
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hz

lemma initial_of_sample (hh : 0 < h) (hg : genuine E (P.sample x))
    (hc : Hill.potential M (P.sample x) ≤ h) : P.clock x = 0 := by
  apply le_antisymm _ (P.clock_mem x).1
  exact le_of_not_gt fun ht => (P.gain_of_sample hh hg ht).not_ge hc

lemma forward (hx : 0 < P.clock x) : Contact M (P.clock x) (P.q x.1) (P.v x.1) := by
  rcases (P.clock_mem x).2.eq_or_lt with h|h
  · rw [h]
    exact (P.path x.1).toContact
  exact ((P.path x.1).truncate ⟨hx,h⟩).contact

lemma zero_source (hh : 0 < h) (he : P.sample x = P.sample y) (hx : P.clock x = 0) :
    x.1 = y.1 := by
  have hg : P.sample y = x.1.val := by rw [← he,sample,hx,P.data]
  have hs := real_data x.1
  rw [← hg] at hs
  have hz := P.initial_of_sample hh hs.1 hs.2.le
  rw [sample,hz,P.data] at hg
  exact Subtype.ext hg.symm

theorem sample_source (hh : 0 < h) (he : P.sample x = P.sample y) : x.1 = y.1 := by
  rcases (P.clock_mem x).1.eq_or_lt with hx|hx
  · exact P.zero_source hh he hx.symm
  rcases (P.clock_mem y).1.eq_or_lt with hy|hy
  · exact (P.zero_source hh he.symm hy.symm).symm
  have hh' := (P.forward hx).inverse (P.forward hy) (distances_eq.mp he)
    ((P.energy _).trans (P.energy _).symm)
  apply Subtype.ext
  rw [← P.data,← P.data y.1]
  exact distances_eq.mpr (hh'.2 _ (left_mem_Icc.mpr hx.le))

theorem sample_injective (hh : 0 < h) : Function.Injective P.sample := by
  rintro ⟨X,u⟩ ⟨Y,w⟩ hw
  have he : X = Y := P.sample_source hh hw
  subst Y
  have ht : u = w := (P.size_strict X).injective (congrArg (inertia M) hw)
  rw [ht]

end Family

end Slice

end ThreeBody.Release

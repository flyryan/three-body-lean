module

public import ThreeBody.ScoreDerivative

/-! # Monotonicity of normalized area until direct collapse

The right derivative at every ordinary instant is fixed by the three
positions and velocities there, including at the prescribed start.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody
open Round
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {b : E} {M : Masses} {T t s : ℝ} {q v : ℝ → Bodies E}

theorem Collapse.gain_sign (H : Collapse M Q b T V) (hq : triangle Q) :
    0 ≤ gain Q V ∧ (gain Q V = 0 ↔ Uniform.equilateral Q) := by
  by_cases he : Uniform.equilateral Q
  · have hh := gain_radial (H.radial_of_equilateral hq he)
    exact ⟨hh.ge,iff_of_true hh he⟩
  have hh := H.shape_test hq he
  exact ⟨hh.le,iff_of_false hh.ne' he⟩

namespace Fall
variable (H : Fall M T q v)
include H

theorem tail (ht : t ∈ Ico 0 T) :
    Fall M (T-t) (fun u => q (t+u)) (fun u => v (t+u)) := by
  have maps : MapsTo (fun u => t+u) (Icc 0 (T-t)) (Icc 0 T) := by
    intro u hu
    exact ⟨add_nonneg ht.1 hu.1,by linarith only [hu.2]⟩
  have good (u : ℝ) (hu : u ∈ Ioo 0 (T-t)) : t+u ∈ Ioo 0 T :=
    ⟨add_pos_of_nonneg_of_pos ht.1 hu.1,by linarith only [hu.2]⟩
  refine ⟨sub_pos.mpr ht.2,H.positions.comp (continuous_const.add continuous_id).continuousOn
    maps,?_,?_,?_,?_,?_⟩
  · rcases ht.1.eq_or_lt with rfl|hp
    · simpa using H.velocities
    have hh := ((H.newton t ⟨hp,ht.2⟩).continuousAt.tendsto).comp
      (show Tendsto (fun s => t+s) (𝓝[>] 0) (𝓝 t) by
        simpa using! (continuous_const.add continuous_id : Continuous (fun s : ℝ => t+s)).continuousAt.continuousWithinAt
          (s := Ioi (0:ℝ)) (x := 0) |>.tendsto)
    simpa only [add_zero,Function.comp_def] using hh
  · intro u hu
    exact H.rank _ ⟨add_nonneg ht.1 hu.1,by linarith only [hu.2]⟩
  · simpa using H.finish
  · intro u hu
    simpa only [Function.comp_def,one_smul] using! (H.speed _ (good u hu)).scomp u ((hasDerivAt_id' u).const_add t)
  · intro u hu
    simpa only [Function.comp_def,one_smul] using! (H.newton _ (good u hu)).scomp u ((hasDerivAt_id' u).const_add t)

theorem later (ht : t ∈ Ico 0 T) :
    Collapse M (q t) (M.center (v t)) (T-t) (v t) :=
  ⟨rfl,_,_,H.tail ht,by simp,by simp⟩

lemma score_slope (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun u => score (q u)) (Round.rate (q t) (v t)) (Ici t) t := by
  apply score_deriv _ (H.rank _ ht)
  rcases ht.1.eq_or_lt with rfl|hp
  · exact (Sundman.of_fall H).starting_velocity
  exact (H.speed _ ⟨hp,ht.2⟩).hasDerivWithinAt

theorem score_sign (ht : t ∈ Ico 0 T) :
    0 ≤ Round.rate (q t) (v t) ∧
      (0 < Round.rate (q t) (v t) ↔ ¬Uniform.equilateral (q t)) := by
  obtain ⟨hh,he⟩ := (H.later ht).gain_sign (H.rank _ ht)
  have hp := pow_pos (Round.half_pos (H.rank _ ht)) 3
  have hm : 0 ≤ Round.rate (q t) (v t) :=
    div_nonneg (mul_nonneg (by norm_num) hh) hp.le
  refine ⟨hm,?_⟩
  rw [lt_iff_le_and_ne, and_iff_right hm,ne_comm,Ne,Round.rate, div_eq_zero_iff,
    or_iff_left hp.ne',mul_eq_zero,or_iff_right (by norm_num : (3:ℝ) ≠ 0),he]

theorem score_mono : MonotoneOn (fun u => score (q u)) (Ico 0 T) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun u => Round.rate (q u) (v u))
    (convex_Ico 0 T)
  · intro u hu
    rcases hu.1.eq_or_lt with rfl|hp
    · exact (H.score_slope hu).continuousWithinAt.mono Ico_subset_Ici_self
    exact (score_deriv (H.speed _ ⟨hp,hu.2⟩).hasDerivWithinAt (H.rank _ hu)).continuousWithinAt
  · rw [interior_Ico]
    intro u hu
    exact score_deriv (H.speed u hu).hasDerivWithinAt (H.rank _ (Ioo_subset_Ico_self hu))
  · exact fun u hu => (H.score_sign (interior_subset hu)).1

theorem score_strict (hs : s ∈ Ico 0 T) (ht : t ∈ Ico 0 T) (hlt : s < t)
    (hn : ¬Uniform.equilateral (q s)) : score (q s) < score (q t) := by
  have hh := (H.score_sign hs).2.mpr hn
  apply (H.score_mono hs ht hlt.le).lt_of_ne
  intro he
  have hd : HasDerivWithinAt (fun a => score (q a)) 0 (Ici s) s := by
    apply (hasDerivWithinAt_const s (Ici s) (score (q s))).congr_of_eventuallyEq _ rfl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)] with u hu h
    have hk : u ∈ Ico 0 T := ⟨hs.1.trans hu,lt_trans h ht.2⟩
    exact le_antisymm ((H.score_mono hk ht (le_of_lt h)).trans he.ge) (H.score_mono hs hk hu)
  exact hh.ne ((uniqueDiffWithinAt_Ici s).eq_deriv _ hd (H.score_slope hs))

end Fall
end ThreeBody

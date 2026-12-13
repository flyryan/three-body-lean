module

public import ThreeBody.SpatialCompact

/-! # Uniform physical time gained in any fixed positive parameter interval -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {ι : Type*} {l : Filter ι} {x : ι → ℝ → Phase} {y : ι → ℝ}

lemma Run.elapsed_limit (H : Run M e z) (ht : 0 ≤ t)
    (hx : ∀ᶠ i in l, Run M e (x i))
    (hy : Tendsto (fun i => x i (y i)) l (𝓝 (z 0))) :
    Tendsto (fun i => clock M e (x i) (y i + t) - clock M e (x i) (y i)) l
      (𝓝 (clock M e z t)) := by
  have h₀ : Tendsto (fun i => segment M e (x i) (y i) 0) l (𝓝 (segment M e z 0 0)) := by
    simp only [segment_zero]
    exact hy.prodMk_nhds tendsto_const_nhds
  have hh := (H.augmented_piece 0 t).limit (y := fun i => segment M e (x i) (y i)) ht
    (augmented_smooth M e) augmented_near h₀ (hx.mono fun i h => h.augmented_piece (y i) t)
  have hs := (continuous_snd.tendsto _).comp hh
  simpa only [segment,Function.comp_def,zero_add,clock_zero,sub_zero] using hs

theorem uniform_gain {D : Set Phase} (hc : IsCompact D)
    (hd : ∀ p ∈ D, 0 < R p ∧ Valid M e p) (ht : 0 < t) :
    ∃ δ > 0, ∀ (z : ℝ → Phase) (s : ℝ), Run M e z → z s ∈ D →
      δ ≤ clock M e z (s+t) - clock M e z s := by
  by_contra! hn
  choose x y hx hy hb using fun n : ℕ => hn (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨p,hp,φ,hφ,h⟩ := hc.tendsto_subseq (x := fun n => x n (y n)) hy
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run (hd p hp).1 (hd p hp).2
  have he := H.elapsed_limit (x := fun n => x (φ n)) (y := fun n => y (φ n)) ht.le
    (Eventually.of_forall fun n => hx (φ n)) (by rw [hz]; exact h)
  have hal := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have he' := le_of_tendsto_of_tendsto he hal
    (Eventually.of_forall fun n => (hb (φ n)).le)
  exact (H.increasing ht).not_ge (by rw [clock_zero]; exact he')

theorem Run.leaves_compacts (H : Run M e z) (hb : BddAbove (lifetime M e z))
    {D : Set Phase} (hc : IsCompact D) (hd : ∀ p ∈ D, 0 < R p ∧ Valid M e p) :
    ∀ᶠ s in atTop, z s ∉ D := by
  obtain ⟨δ,hδ,hg⟩ := uniform_gain hc hd zero_lt_one
  have ht := tendsto_atTop_ciSup H.increasing.monotone hb
  have hh := (ht.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub ht
  rw [sub_self] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hδ)] with s hs
  exact fun h => hs.not_ge (hg z s H h)

theorem Run.no_trap (H : Run M e z) (hb : BddAbove (lifetime M e z))
    (ha : 0 < a) (b : ℝ) : ∀ᶠ s in atTop, a ≤ R (z s) → b < ‖z s‖ := by
  have h := H.leaves_compacts hb (corridor_compact M e a b)
    (fun _ hp => ⟨ha.trans_le hp.2.1,hp.2.2⟩)
  filter_upwards [h] with s hs
  exact fun h₁ => lt_of_not_ge fun h₂ =>
    hs ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using h₂,h₁,H.valid s⟩

end ThreeBody.Space

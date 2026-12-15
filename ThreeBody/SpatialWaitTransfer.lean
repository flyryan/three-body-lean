module

public import ThreeBody.SpatialWaitSynchronize

/-! # Squeeze the physical deadline between two pass counts -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Wait
open Variation Spacing Tube MeasureTheory
open Depth (Pass)
open BoundedPair (lengthAt)
variable {k l b T s t δ ρ c a z h R ε : ℝ} {φ : ℝ → ℝ} {H : Curve φ}
variable {P : ℝ}

lemma lower_time (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P)) (hp : 0 < P)
    (ha : 0 < a) (hz : a < z) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), first φ a h (level H c h) ⊆ before φ (z*P/h) (level H c h) := by
  have hz' := ha.trans hz
  have hs := (hsmall.const_add P).mul_const a
  rw [add_zero] at hs
  obtain ⟨ε,hε,he⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (hs.eventually (gt_mem_nhds (show P*a < z*P by nlinarith)))).exists
  obtain ⟨N,hN⟩ := synchronize g F hf a hε
  have ht := hsmall.const_mul (6*((N:ℝ)+1))
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds (mul_pos hz' hp)),
    hsmall.eventually (gt_mem_nhds zero_lt_one)] with h hh h₁ h₂
  have hh' : 0 < h := hh
  intro k hk
  simp only [first,within,mem_iUnion] at hk
  obtain ⟨i,hi,hu⟩ := hk
  obtain ⟨G⟩ := H.pull hu.1
  have he' := (G.date_pos i).le
  refine ⟨hu.1,G.D,G.f,G.trial.run,G.date i,he',?_,(G.duration he').1,(iff_hit G).mp hu⟩
  rw [lt_div_iff₀ hh']
  rcases lt_or_ge i N with hlt|hge
  · have hx := (G.date_range i).2
    have hm : (i:ℝ) ≤ N := by exact_mod_cast hlt.le
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hx,hm]) hh'.le) h₁
  have hm := left_scale ha hh' hi
  have hu' := (hN i hge _ hh' h₂.le hm k hu G).2
  linarith only [mul_lt_mul_of_pos_right hu' hh',
    mul_le_mul_of_nonneg_left hm (add_pos hp hε).le,he]

lemma upper_time (g : Laws H c) (F : Sweep (φ H.tuned) H.tuned)
    (hf : Tendsto (fun i : ℕ => F.date i/((i:ℝ)+1)) atTop (𝓝 P)) (hp : 0 < P)
    (hz : 0 < z) (hb : z < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), before φ (z*P/h) (level H c h) ⊆ first φ b h (level H c h) := by
  have hb' := hz.trans hb
  have hs := (hsmall.const_sub P).mul_const b
  rw [sub_zero] at hs
  obtain ⟨ε,hε,he,hp'⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    ((hs.eventually (lt_mem_nhds (show z*P < P*b by nlinarith))).and
      (hsmall.eventually (gt_mem_nhds hp)))).exists
  obtain ⟨N,hN⟩ := synchronize g F hf (4*(z*P+10)) hε
  have ht := (hsmall.const_mul 10).const_add (z*P)
  rw [mul_zero,add_zero] at ht
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds he),
    hsmall.eventually (gt_mem_nhds zero_lt_one),small_enough H c,
    (cut_top hb').eventually (eventually_ge_atTop N)] with h hh h₁ h₂ h₃ h₄
  have hh' : 0 < h := hh
  intro k hk
  obtain ⟨G,s,hs',ht',hr⟩ := regular_visit H hk
  obtain ⟨i,hi,hu⟩ := witness G h₃ (G.ray.nonneg hs') hr
  refine (iff_within G).mpr ⟨i,?_,hu⟩
  by_contra! hhi
  have hm := right_scale hh' hhi
  rw [lt_div_iff₀ hh'] at ht'
  have hx : G.date i * h < z*P+10*h := by
    linarith only [ht',mul_le_mul_of_nonneg_right hi hh'.le]
  have hy : h*((i:ℝ)+1) ≤ 4*(z*P+10) := by
    linarith only [mul_le_mul_of_nonneg_right (G.date_range i).1 hh'.le,hx,h₂]
  have hl := (hN i (h₄.trans hhi) _ hh' h₂.le hy k ((iff_hit G).mpr hu) G).1
  linarith only [mul_lt_mul_of_pos_right hl hh',
    mul_lt_mul_of_pos_left hm (sub_pos.mpr hp'),h₁,hx]

end Tidal.Shooting.Slow.Wait

end ThreeBody.Space

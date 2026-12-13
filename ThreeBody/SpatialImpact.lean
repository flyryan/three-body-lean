module

public import ThreeBody.SpatialCubic

/-! # The exact mass-dependent two-thirds law at all three types of binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Run
variable (H : Run M e z)
include H

lemma inverse_punctured (t : ℝ) :
    Tendsto (inverse M e z) (𝓝[≠] (clock M e z t)) (𝓝[≠] t) := by
  apply tendsto_nhdsWithin_iff.mpr
  have hh := H.inverse_cont (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩)
  rw [ContinuousAt,H.back] at hh
  refine ⟨hh.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (H.live_open.mem_nhds (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩))] with u hu h
  exact fun he => hu ((H.forth h).symm.trans (congrArg (clock M e z) he))

lemma read_limit {A : Type*} [TopologicalSpace A] {f g : ℝ → A} {v : A}
    (hh : Tendsto f (𝓝[≠] t) (𝓝 v)) (he : ∀ s, g (clock M e z s) = f s) :
    Tendsto g (𝓝[≠] (clock M e z t)) (𝓝 v) := by
  apply (hh.comp (H.inverse_punctured t)).congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (H.live_open.mem_nhds (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩))] with u hu
  rw [Function.comp_apply,←he,H.forth hu]

lemma point (t : ℝ) : orbit M e z (clock M e z t) = pos M (z t) := by
  rw [inside (show clock M e z t ∈ lifetime M e z from ⟨t,rfl⟩),(H.sync t).1]

lemma factor (t : ℝ) : ContinuousAt (fun u => β M e (z u)) t :=
  (β_smooth M e (H.full t).1).continuousAt.comp H.full.cont.continuousAt

theorem collision₁ (hz : r₁ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).2.1 - (orbit M e z u).1‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₁+M.m₂)/2))) := by
  obtain ⟨hr,ha,hb,_⟩ := (H.valid t).binary₁ (H.full t).1 hz
  let g (s : ℝ) := β M e (z s) * (r₂ (z s) * r₃ (z s))
  have hd : HasDerivAt (fun s => (z s).1.1) (β M e (z t) • X₁ M (z t)) t :=
    (H.full t).2.fst.fst
  have hg : ContinuousAt g t := (H.factor t).mul
    (((r₂_continuous.comp H.full.cont).mul (r₃_continuous.comp H.full.cont)).continuousAt)
  have hp : 0 < g t := mul_pos (β_pos _ _ _) (mul_pos ha hb)
  have hX : ‖β M e (z t) • X₁ M (z t)‖^2 = (g t)^2 * (M.G*(M.m₁+M.m₂)/2) := by
    rw [norm_smul,Real.norm_of_nonneg (β_pos _ _ _).le,mul_pow,(H.valid t).X₁_sq (H.full t).1 hz]
    unfold g
    ring
  have hτ (s : ℝ) : HasDerivAt (clock M e z) (g s * ‖(z s).1.1‖^2) s := by
    convert! H.clock_deriv s using 1
    unfold g tick vol r₁ r₂ r₃
    ring
  have hh := cubic_law hd hr hg hp hX
    (half_pos (mul_pos M.grav (add_pos M.h₁ M.h₂))) hτ
  apply H.read_limit hh
  intro s
  have he := (H.valid s).edges.1
  unfold leftGap at he
  rw [H.point,he,Q_norm]

theorem collision₂ (hz : r₂ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).2.2 - (orbit M e z u).2.1‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₂+M.m₃)/2))) := by
  obtain ⟨hr,ha,hb,_⟩ := (H.valid t).binary₂ (H.full t).1 hz
  let g (s : ℝ) := β M e (z s) * (r₃ (z s) * r₁ (z s))
  have hd : HasDerivAt (fun s => (z s).1.2.1) (β M e (z t) • X₂ M (z t)) t :=
    (H.full t).2.fst.snd.fst
  have hg : ContinuousAt g t := (H.factor t).mul
    (((r₃_continuous.comp H.full.cont).mul (r₁_continuous.comp H.full.cont)).continuousAt)
  have hp : 0 < g t := mul_pos (β_pos _ _ _) (mul_pos ha hb)
  have hX : ‖β M e (z t) • X₂ M (z t)‖^2 = (g t)^2 * (M.G*(M.m₂+M.m₃)/2) := by
    rw [norm_smul,Real.norm_of_nonneg (β_pos _ _ _).le,mul_pow,(H.valid t).X₂_sq (H.full t).1 hz]
    unfold g
    ring
  have hτ (s : ℝ) : HasDerivAt (clock M e z) (g s * ‖(z s).1.2.1‖^2) s := by
    convert! H.clock_deriv s using 1
    unfold g tick vol r₁ r₂ r₃
    ring
  have hh := cubic_law hd hr hg hp hX
    (half_pos (mul_pos M.grav (add_pos M.h₂ M.h₃))) hτ
  apply H.read_limit hh
  intro s
  have he := (H.valid s).edges.2.1
  unfold rightGap at he
  rw [H.point,he,Q_norm]

theorem collision₃ (hz : r₃ (z t) = 0) :
    Tendsto (fun u => ‖(orbit M e z u).1 - (orbit M e z u).2.2‖^3 /
      (u - clock M e z t)^2) (𝓝[≠] (clock M e z t)) (𝓝 (9*(M.G*(M.m₃+M.m₁)/2))) := by
  obtain ⟨hr,ha,hb,_⟩ := (H.valid t).binary₃ (H.full t).1 hz
  let g (s : ℝ) := β M e (z s) * (r₁ (z s) * r₂ (z s))
  have hd : HasDerivAt (fun s => (z s).1.2.2) (β M e (z t) • X₃ M (z t)) t :=
    (H.full t).2.fst.snd.snd
  have hg : ContinuousAt g t := (H.factor t).mul
    (((r₁_continuous.comp H.full.cont).mul (r₂_continuous.comp H.full.cont)).continuousAt)
  have hp : 0 < g t := mul_pos (β_pos _ _ _) (mul_pos ha hb)
  have hX : ‖β M e (z t) • X₃ M (z t)‖^2 = (g t)^2 * (M.G*(M.m₃+M.m₁)/2) := by
    rw [norm_smul,Real.norm_of_nonneg (β_pos _ _ _).le,mul_pow,(H.valid t).X₃_sq (H.full t).1 hz]
    unfold g
    ring
  have hτ (s : ℝ) : HasDerivAt (clock M e z) (g s * ‖(z s).1.2.2‖^2) s := by
    convert! H.clock_deriv s using 1
    unfold g tick vol r₁ r₂ r₃
    ring
  have hh := cubic_law hd hr hg hp hX
    (half_pos (mul_pos M.grav (add_pos M.h₃ M.h₁))) hτ
  apply H.read_limit hh
  intro s
  have he := (H.valid s).edges.2.2
  change (pos M (z s)).1 - (pos M (z s)).2.2 = _ at he
  rw [H.point,he,Q_norm]

end Run

end ThreeBody.Space

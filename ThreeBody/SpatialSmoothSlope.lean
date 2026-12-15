module

public import ThreeBody.SpatialTuneResults
public import Mathlib.Analysis.ODE.Gronwall

/-! # Strict derivatives as limits of two-point quotients -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
/-- Approach the diagonal through two distinct real arguments. -/
def off (k : ℝ) := 𝓝[{p : ℝ × ℝ | p.1 ≠ p.2}] (k,k)

def quot (f : ℝ → X) (p : ℝ × ℝ) := (p.1-p.2)⁻¹ • (f p.1-f p.2)

lemma of_fixed (k : ℝ) : Tendsto (fun x => (x,k)) (𝓝[≠] k) (off k) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds,
      self_mem_nhdsWithin⟩

instance (k : ℝ) : (off k).NeBot := (of_fixed k).neBot

lemma both {P : ℝ → Prop} (h : ∀ᶠ x in 𝓝 k, P x) :
    ∀ᶠ p in off k, P p.1 ∧ P p.2 ∧ p.1 ≠ p.2 := by
  have ha : Tendsto Prod.fst (off k) (𝓝 k) :=
    (continuous_fst.tendsto (k,k)).mono_left nhdsWithin_le_nhds
  have hb : Tendsto Prod.snd (off k) (𝓝 k) :=
    (continuous_snd.tendsto (k,k)).mono_left nhdsWithin_le_nhds
  exact (ha.eventually h).and ((hb.eventually h).and self_mem_nhdsWithin)

lemma scaled (h : k ≠ l) (x : X) : (k-l)⁻¹ • ((k-l) • x) = x :=
  inv_smul_smul₀ (sub_ne_zero.mpr h) x

lemma norm_quot (f : ℝ → X) (p : ℝ × ℝ) (h : p.1 ≠ p.2) (v : X) :
    ‖quot f p - v‖ = ‖f p.1-f p.2-(p.1-p.2) • v‖/|p.1-p.2| := by
  rw [quot,←show (p.1-p.2)⁻¹ • ((p.1-p.2) • v) = v from scaled h v]
  rw [←smul_sub,scaled h v,norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_eq_div]

theorem strict {f : ℝ → X} :
    HasStrictDerivAt f v k ↔ Tendsto (quot f) (off k) (𝓝 v) := by
  rw [hasStrictDerivAt_iff_hasStrictFDerivAt,hasStrictFDerivAt_iff_isLittleO,
    Asymptotics.isLittleO_iff,Metric.tendsto_nhds]
  constructor
  · intro h ε he
    have hx := (h (show 0 < ε/2 by positivity)).filter_mono
      (show off k ≤ 𝓝 (k,k) from nhdsWithin_le_nhds)
    filter_upwards [hx,show ∀ᶠ p in off k, p.1 ≠ p.2 from self_mem_nhdsWithin] with p hp hn
    rw [dist_eq_norm,norm_quot _ _ hn,div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn))]
    exact hp.trans_lt (mul_lt_mul_of_pos_right (half_lt_self he)
      (abs_pos.mpr (sub_ne_zero.mpr hn)))
  intro h ε he
  have hh := eventually_nhdsWithin_iff.mp (h ε he)
  filter_upwards [hh] with p hp
  rcases eq_or_ne p.1 p.2 with ha|ha
  · simp [ha]
  have hu := hp ha
  rw [dist_eq_norm,norm_quot _ _ ha,div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ha))] at hu
  exact hu.le

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space

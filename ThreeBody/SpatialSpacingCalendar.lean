module

public import ThreeBody.SpatialSpacingCycle

/-! # Sampling any periodic function on the physical close-pass clock -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Spacing
open Variation
variable {k l b T s t δ : ℝ}
open Burrau (moment)
open Tilt (mass axis base normal)
open RadialPhase (reaction)
variable {p q r a : ℝ} {φ : ℝ → ℝ}

variable {P ω a θ c : ℝ} {d : ℕ → ℝ} {h : ℝ → ℝ} {F : Sweep p k}

def TimeLaw (d : ℕ → ℝ) (P : ℝ) : Prop :=
  ∃ L, Tendsto (fun n : ℕ => d n - ((n:ℝ)+1)*P) atTop (𝓝 L)

theorem calendar (g : RadialPhase.Schedule F.f a ω θ h T c) :
    TimeLaw F.date (2*π/ω) := by
  obtain ⟨L,hL⟩ := F.late_calendar g
  have ha := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp F.increasing_time
  have hz : Tendsto (fun n : ℕ => F.date n - (2*π/ω * ((n:ℝ)+1)+L))
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (ha.const_div_atTop c)
    filter_upwards [hL] with n hn
    rw [Real.norm_eq_abs]
    exact (le_div_iff₀ (sq_pos_of_pos (F.date_pos n))).mpr hn
  refine ⟨L,?_⟩
  have ht := hz.add_const L
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  ring

lemma step (g : TimeLaw d P) :
    Tendsto (fun n => d (n+1) - d n) atTop (𝓝 P) := by
  obtain ⟨L,hL⟩ := g
  have he := ((hL.comp (tendsto_add_atTop_nat 1)).sub hL).add_const P
  rw [sub_self,zero_add] at he
  refine he.congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
  ring

lemma samples {X : Type} [TopologicalSpace X] {f : ℝ → X}
    (g : TimeLaw d P) (hf : Continuous f) (hp : Function.Periodic f P) :
    ∃ x, Tendsto (fun n => f (d n)) atTop (𝓝 x) := by
  obtain ⟨L,hL⟩ := g
  refine ⟨f L,((hf.tendsto L).comp hL).congr fun n => ?_⟩
  have he := hp.nat_mul (n+1) (d n - ((n:ℝ)+1)*P)
  rw [Nat.cast_add,Nat.cast_one,sub_add_cancel] at he
  exact he.symm

lemma oscillates (a θ : ℝ) (hw : 0 < ω) :
    Function.Periodic (Average.oscillation a ω θ) (2*π/ω) := by
  intro u
  have he := RadialPhase.anomaly_shift (ω*u+θ) 1
  rw [Int.cast_one,one_mul] at he
  have hh : ω*(u+2*π/ω)+θ = ω*u+θ+2*π := by field_simp;ring
  simp only [Average.oscillation,hh,Average.square_integral,he,Average.wave,
    sin_add_two_pi,cos_add_two_pi]

end Tidal.Shooting.Slow.Spacing

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombImpactJetResponse

/-! # The fourth coefficient locates the pair up to equal masses -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
lemma limit_from_cube (h : Tendsto (fun u => p u^3) (𝓝[≠] 0) (𝓝 (a^3))) :
    Tendsto p (𝓝[≠] 0) (𝓝 a) := by
  have hm : StrictMono (fun t : ℝ => t^3) := (show Odd 3 by decide).strictMono_pow
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    exact (h.eventually (lt_mem_nhds (hm hb))).mono fun _ ht => hm.lt_iff_lt.mp ht
  intro b hb
  exact (h.eventually (gt_mem_nhds (hm hb))).mono fun _ ht => hm.lt_iff_lt.mp ht

lemma positive_cube (h : 0<a) : ∃ b : ℝ, 0<b ∧ b^3=a := by
  refine ⟨a^((3:ℝ)⁻¹),Real.rpow_pos_of_pos h _,?_⟩
  simpa using Real.rpow_inv_natCast_pow h.le (by decide : (3:ℕ) ≠ 0)

lemma sample_cube (p : ℝ → ℝ) (s : ℝ) :
    Tendsto (fun t => (t-s)^2*sensor p t^3) (𝓝[≠] s) (𝓝 η) ↔
    Tendsto (fun u => sample p s u ^ 3) (𝓝[≠] 0) (𝓝 η) := by
  rw [←cube_away s,tendsto_map'_iff]
  have he : (fun t => (t-s)^2*sensor p t^3) ∘ (fun u => s+u^3) =
      fun u => sample p s u ^ 3 := by
    ext u
    simp only [Function.comp_apply,sample,add_sub_cancel_left]
    ring
  rw [he]

lemma sample_limit (j : Pulse p s η) (ha : a^3=η) :
    Tendsto (sample p s) (𝓝[≠] 0) (𝓝 a) :=
  limit_from_cube (ha.symm ▸ (sample_cube p s).mp j.2)

lemma Jet.pulse (h : Jet 4 p s q t) (j : RecordAt p s) (k : RecordAt q t)
    (ha : Pulse p s η) : Pulse q t η := by
  obtain ⟨b,_,hb⟩ := positive_cube ha.1
  have hp := sample_limit ha hb
  have he := Jet.read (n:=0) j k h
  have hh := hp.sub (show Tendsto (fun u => sample p s u-sample q t u) (𝓝[≠] 0) (𝓝 0)
    from by simpa only [Lead,pow_zero,div_one] using he)
  simp only [sub_sub_cancel,sub_zero] at hh
  exact ⟨ha.1,(sample_cube q t).mpr (hb ▸ hh.pow 3)⟩

lemma Site.pulse (j : Site M e D f τ) : Pulse (inertiaAt M f) τ (signature M) := by
  obtain ⟨d,k⟩ := j.sight
  exact ⟨sig_pos M,k.refined.residue⟩

lemma Site.gap_lead (j : Site M e D f τ) (ha : a^3=9*gm M/2) :
    Lead 2 (fun u => lengthAt f (τ+u^3)) a := by
  have hp := gm_pos M
  have h := j.arc.first_clock.inv₀ (by positivity)
  rw [inv_div] at h
  unfold Lead
  apply limit_from_cube
  rw [ha]
  apply (h.comp (cube_punctured τ)).congr'
  filter_upwards with u
  simp only [Function.comp_apply,inv_div,add_sub_cancel_left,div_pow,←pow_mul]

end Impact

end Tidal.LongRange

end ThreeBody.Space

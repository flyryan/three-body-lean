module

public import ThreeBody.SpaceFlyoutCoulombImpactRecord

/-! # Recover an excluded mass and the conserved spin from the scalar germ -/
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
open Shooting.Inclined (total angular_vector vector_eq)
open Drifting (outerSpin)
open Ejection.Cycle (labels masses)
open Inertia (Listed marker)
variable {N₁ N₂ : Masses} {h₀ a₁ a₂ δ₁ δ₂ : ℝ}
lemma bounded_sensor (H : Flight M e D f) (ht : τ ∈ D) (ho : Sundman.ordinary (f τ)) :
    Tendsto (fun t => (t-τ)^2*(sensor (inertiaAt M f) t)^3) (𝓝[≠] τ) (𝓝 0) := by
  have hc := (H.laws _ ht).cont
  obtain ⟨h₁,h₂,h₃⟩ := (ordinary_edges _).mp ho
  have hn := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h₃))
  have hb : ContinuousAt (fun t => M.binding (f t)) τ :=
    ((continuousAt_const.div (hc.snd.fst.sub hc.fst).norm (norm_ne_zero_iff.mpr h₁)).add
      (continuousAt_const.div (hc.snd.snd.sub hc.snd.fst).norm (norm_ne_zero_iff.mpr h₂))).add
        (continuousAt_const.div (hc.snd.snd.sub hc.fst).norm (norm_ne_zero_iff.mpr hn))
  have he := ((nearby τ).pow 2).mul
    (((hb.tendsto.mono_left (nhdsWithin_le_nhds (s:={τ}ᶜ))).const_add (2*e)).pow 3)
  rw [show (0:ℝ)^2=0 by norm_num,zero_mul] at he
  refine he.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (H.isOpen.mem_nhds ht),
    (H.laws _ ht).isolated] with t hu hv
  rw [sensor_eq H hu hv]

lemma Read.not_regular (j : Read M (inertiaAt M f) τ a e ι) (H : Flight M e' D f)
    (ht : τ ∈ D) : ¬ Sundman.ordinary (f τ) := by
  obtain ⟨N,_,_,_,hb,_⟩ := j
  exact fun ho => (sig_pos N).ne' (tendsto_nhds_unique hb.residue (bounded_sensor H ht ho))

/-- At a positive-inertia point, prescribing the energy recovers the
squared norm of the conserved angular momentum. -/
theorem one (H : MaximalFlight M Q V D f) (ht : τ ∈ D) :
    Read M (inertiaAt M f) τ a (M.energyOf Q V) ι ↔
    Excluded M f τ a ∧ ι = spinSquare M Q V := by
  constructor
  · intro j
    obtain ⟨b,hb⟩ := (hit_iff (M:=M)).mp (j.not_regular H.flight ht)
    obtain ⟨rfl,he⟩ := j.compare (record H ht hb)
    exact ⟨hb,add_left_cancel he⟩
  rintro ⟨h,rfl⟩
  exact record H ht h

theorem one_energy (H : MaximalFlight M Q V D f) (ht : τ ∈ D) :
    Read M (inertiaAt M f) τ a e (spinSquare M Q V) ↔
    Excluded M f τ a ∧ e = M.energyOf Q V := by
  constructor
  · intro j
    obtain ⟨b,hb⟩ := (hit_iff (M:=M)).mp (j.not_regular H.flight ht)
    obtain ⟨rfl,he⟩ := j.compare (record H ht hb)
    have hi : 0 < inertiaAt M f τ := (H.flight.laws _ ht).apart
    exact ⟨hb,mul_left_cancel₀ (by norm_num : (18:ℝ) ≠ 0)
      (mul_right_cancel₀ hi.ne' (add_right_cancel he))⟩
  rintro ⟨h,rfl⟩
  exact record H ht h

/-- The identity only uses samples on some neighborhood of τ. -/
theorem one_germ (H : MaximalFlight M Q V D f) (ht : τ ∈ D) (hp : p =ᶠ[𝓝 τ] inertiaAt M f) :
    Read M p τ a (M.energyOf Q V) ι ↔
    Excluded M f τ a ∧ ι = spinSquare M Q V :=
  Iff.trans ⟨fun j => j.transport hp,fun j => j.transport hp.symm⟩ (one H ht)

end Impact

end Tidal.LongRange

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutCoulombDelayed

/-! # A bounded signal cannot hide a persistent first difference in higher differences -/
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
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
lemma Lost.extend (hh : Lost h (Echo.step h p)) (n : ℕ) :
    Tendsto (fun t => Echo.step ((n:ℝ)*h) p t - n*Echo.step h p t) atTop (𝓝 0) := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,step,add_zero,sub_self]
    exact tendsto_const_nhds
  | succ n ih =>
    have hg := Tendsto.add (hh.nat n) ih
    rw [add_zero] at hg
    refine hg.congr fun t => ?_
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*h) h,step_add p h]
    change Echo.step h p (t+n*h)-Echo.step h p t + _ = _
    ring

lemma Finite.drop (hp : Finite p) (hh : Lost h (Echo.step h p)) : Lost h p := by
  obtain ⟨b,hb,hp⟩ := hp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*b+1)/ε)
  have hn' := (div_lt_iff₀ hε).mp hn
  have hn₀ : 0 < (n:ℝ) := lt_trans (by positivity) hn
  filter_upwards [hp,(tendsto_atTop_add_const_right atTop (n*h)
    (tendsto_id (α:=ℝ))).eventually hp,
    (Metric.tendsto_nhds.mp (hh.extend n)) 1 one_pos] with t ht ht' hv
  change |p (t+n*h)| ≤ b at ht'
  rw [Real.dist_eq,sub_zero] at hv ⊢
  refine lt_of_mul_lt_mul_left ?_ hn₀.le
  have hb' : |Echo.step (n*h) p t| ≤ 2*b :=
    (abs_sub _ _).trans ((add_le_add ht' ht).trans (by linarith))
  have hw := abs_le.mp hb'
  have he := abs_lt.mp hv
  rw [show (n:ℝ) * |Echo.step h p t| = |n*Echo.step h p t| by rw [abs_mul,abs_of_pos hn₀]]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma Finite.affine (hp : Finite p) (hh : Tendsto (bend h p) atTop (𝓝 a)) :
    a = 0 ∧ Lost h p := by
  rw [bend_step] at hh
  have ht : Lost h (Echo.step h (Echo.step h p)) := by
    have lim := (tendsto_delay hh h).sub hh
    rw [sub_self] at lim
    exact lim
  have hg := (hp.step h).drop ht
  exact ⟨tendsto_nhds_unique hh hg,hp.drop hg⟩

end Echo

end Tidal.LongRange

end ThreeBody.Space

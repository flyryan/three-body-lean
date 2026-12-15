module

public import ThreeBody.SpaceFlyoutCoulombInversion

/-! # Comparing a bounded signal with its own delays -/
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
/-- Unscaled first and second differences, using an ordinary physical delay. -/
def step (h : ℝ) (p : ℝ → ℝ) (t : ℝ) := p (t+h) - p t
def bend (h : ℝ) (p : ℝ → ℝ) (t : ℝ) := p (t+2*h) + p t - 2*p (t+h)

def Lost (h : ℝ) (p : ℝ → ℝ) := Tendsto (step h p) atTop (𝓝 0)
def Blur (h : ℝ) (p : ℝ → ℝ) := Tendsto (bend h p) atTop (𝓝 0)

lemma bend_step (p : ℝ → ℝ) (h : ℝ) : bend h p = step h (step h p) := by
  funext t
  unfold bend step
  rw [show t+h+h=t+2*h by ring]
  ring

lemma sub_bend (h : ℝ) (p q : ℝ → ℝ) :
    bend h (fun t => p t-q t) = fun t => bend h p t - bend h q t := by
  funext t
  unfold bend
  ring

lemma Finite.sub (hp : Finite p) (hq : Finite q) : Finite (fun t => p t-q t) := by
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,hb,hq⟩ := hq
  refine ⟨a+b,add_nonneg ha hb,?_⟩
  filter_upwards [hp,hq] with t ht hu
  exact (abs_sub _ _).trans (add_le_add ht hu)

lemma Finite.delay (hp : Finite p) (h : ℝ) : Finite (fun t => p (t+h)) := by
  obtain ⟨b,hb,hp⟩ := hp
  exact ⟨b,hb,(tendsto_atTop_add_const_right atTop h (tendsto_id (α:=ℝ))).eventually hp⟩

lemma Finite.step (hp : Finite p) (h : ℝ) : Finite (Echo.step h p) :=
  (hp.delay h).sub hp

lemma step_add (p : ℝ → ℝ) (h k t : ℝ) :
    step (h+k) p t = step h p (t+k) + step k p t := by
  unfold step
  rw [show t+(h+k) = t+k+h by ring]
  ring

lemma tendsto_delay (hp : Tendsto p atTop (𝓝 a)) (h : ℝ) :
    Tendsto (fun t => p (t+h)) atTop (𝓝 a) :=
  hp.comp (tendsto_atTop_add_const_right atTop h (tendsto_id (α:=ℝ)))

lemma Lost.add (hh : Lost h p) (hl : Lost l p) : Lost (h+l) p := by
  have he := (tendsto_delay hh l).add hl
  rw [add_zero] at he
  exact he.congr (fun t => (step_add p h l t).symm)

lemma Lost.neg (hh : Lost h p) : Lost (-h) p := by
  have he := (tendsto_delay hh (-h)).neg
  rw [neg_zero] at he
  refine he.congr fun t => ?_
  dsimp [step]
  rw [neg_sub,add_assoc,neg_add_cancel,add_zero]

lemma Lost.diff (hh : Lost h p) (hl : Lost l p) : Lost (h-l) p := by
  rw [sub_eq_add_neg]
  exact hh.add hl.neg

lemma Lost.nat (hh : Lost h p) (n : ℕ) : Lost (n*h) p := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    have eq : step 0 p = fun _ => 0 := funext fun t => by simp [step]
    exact show Tendsto _ _ _ from eq.symm ▸ (tendsto_const_nhds (x:=(0:ℝ)))
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    exact ih.add hh

end Echo

end Tidal.LongRange

end ThreeBody.Space

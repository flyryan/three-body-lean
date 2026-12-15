module

public import ThreeBody.SpaceFlyoutCoulombBendLimit

/-! # Two fixed delays give arbitrarily fine time information -/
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
lemma Lost.grid (hh : Lost h p) (hs : Lost (√2*h) p) (n : ℕ) :
    Lost ((√2-1)^n*h) p ∧ Lost (√2*((√2-1)^n*h)) p := by
  induction n with
  | zero => simpa only [pow_zero,one_mul] using And.intro hh hs
  | succ n ih =>
    let a := (√2-1)^n*h
    have he : (√2-1)^(n+1)*h = √2*a-a := by dsimp [a]; ring
    have hu : √2*((√2-1)^(n+1)*h) = a-(√2*a-a) := by
      rw [he]
      have hc := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
      linear_combination a * hc
    rw [hu,he]
    exact ⟨ih.2.diff ih.1,ih.1.diff (ih.2.diff ih.1)⟩

lemma Lost.approx (hh : Lost h p) (hs : Lost (√2*h) p) (hh₀ : 0 < h)
    (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ b ∈ Icc 0 a, a-b < ε ∧ Lost b p := by
  have hi : 0 < √2-1 := by
    nlinarith [Real.sqrt_nonneg 2,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hj : √2-1 < 1 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one hi.le hj).mul_const h
  rw [zero_mul] at hg
  obtain ⟨n,hn⟩ := (hg.eventually (gt_mem_nhds hε)).exists
  let d := (√2-1)^n*h
  have hd : 0 < d := by unfold d; positivity
  have hl : d < ε := hn
  let m := ⌊a/d⌋₊
  have h₁ : m*d ≤ a := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg ha hd.le))
  have h₂ : a < (m+1:ℝ)*d := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  exact ⟨m*d,⟨by positivity,h₁⟩,by linarith only [h₂,hl],(hh.grid hs n).1.nat m⟩

def Tame (p : ℝ → ℝ) :=
  ∃ B > 0, ∀ᶠ t in atTop, ∀ s ≥ t, |p s-p t| ≤ B*(s-t)

lemma Tame.sub (hp : Tame p) (hq : Tame q) : Tame (fun t => p t-q t) := by
  obtain ⟨a,ha,hp⟩ := hp
  obtain ⟨b,hb,hq⟩ := hq
  refine ⟨a+b,add_pos ha hb,?_⟩
  filter_upwards [hp,hq] with t ht hu
  intro s hs
  rw [show p s-q s-(p t-q t) = (p s-p t)-(q s-q t) by ring,add_mul]
  exact (abs_sub _ _).trans (add_le_add (ht s hs) (hu s hs))

theorem calm_pair (hp : Tame p) (hh₀ : 0 < h)
    (hh : Lost h p) (hs : Lost (√2*h) p) : Calm p := by
  obtain ⟨c,hc,hp⟩ := hp
  intro a ha
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨b,hb,hb',hk⟩ := hh.approx hs hh₀ ha (show 0 < ε/2/c by positivity)
  have hl := (lt_div_iff₀' hc).mp hb'
  filter_upwards [(tendsto_atTop_add_const_right atTop b
    (tendsto_id (α:=ℝ))).eventually hp,Metric.tendsto_nhds.mp hk (ε/2) (by positivity)]
    with t ht hu
  have hz := ht (t+a) (add_le_add_right hb.2 t)
  rw [Real.dist_eq,sub_zero] at hu ⊢
  rw [id_eq,show t+a-(t+b) = a-b by ring] at hz
  change |p (t+b)-p t| < ε/2 at hu
  exact (abs_sub_le _ (p (t+b)) _).trans_lt (by linarith only [hz,hu,hl])

end Echo

end Tidal.LongRange

end ThreeBody.Space

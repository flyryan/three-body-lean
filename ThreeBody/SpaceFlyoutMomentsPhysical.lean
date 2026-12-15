module

public import ThreeBody.SpaceFlyoutMomentsCount

/-! # Identifying a counted velocity with an actual collision in physical time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
open Tidal.Shooting.Slow Tidal.Shooting.Depth
namespace Tidal.Shooting.Moments
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Tilt Tilt.Kick
open Tidal.BoundedPair (clearance)
open Tidal.Detection (rho)
open Tidal.RadialPhase (lenz pairing)
variable (F : Sweep p k)
open Tidal.Shooting.Steps
variable {g : Curve φ}
variable {j u : ℕ}

variable {τ : ℕ → ℝ}

/-- Existence of an actual zero of the distance, not a threshold visit. -/
def collisionSet (φ : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {k | k ∈ Icc a b ∧ ∃ D f, MaximalFlight mass initial (Tilt.velocity (φ k) k) D f ∧
    ∃ t ∈ D, 0 ≤ t ∧ lengthAt f t = 0}

lemma pass_zero (h : Report g k D f τ) (ht : 0 ≤ t) :
    lengthAt f t = 0 ↔ ∃ i, t = τ i ∧ k = g.contact i := by
  constructor
  · intro hz
    have hh : Hit f t := by
      refine ⟨ht,le_antisymm ?_ (le_time f ht)⟩
      rw [hz]
      apply (glb f).2
      rintro _ ⟨_,_,rfl⟩
      exact norm_nonneg _
    obtain ⟨i,rfl,_⟩ := (h.exact t).mp hh
    have hd := (h.depths i).1
    refine ⟨i,rfl,sub_eq_zero.mp (sq_eq_zero_iff.mp ?_)⟩
    linarith only [hd,hz,sq_nonneg (k-g.contact i)]
  rintro ⟨i,rfl,hi⟩
  have he := (h.depths i).2
  rw [hi,sub_self] at he
  exact le_antisymm (by linarith only [he]) (norm_nonneg _)

lemma unique_zero (h : Report g (g.contact n) D f τ) :
    0 < τ n ∧ τ n ∈ D ∧ lengthAt f (τ n) = 0 ∧
    (∀ t ≥ 0, lengthAt f t = 0 ↔ t = τ n) ∧
    (∀ t ≥ 0, ¬ Sundman.ordinary (f t) ↔ t = τ n) := by
  have hp : 0 < τ n := (show 0 < ((n:ℝ)+1)/4 by positivity).trans_le (h.dates n).1
  have hi (t : ℝ) : (∃ i, t = τ i ∧ g.contact n = g.contact i) ↔ t = τ n := by
    constructor
    · rintro ⟨i,h₁,h₂⟩
      exact h₁.trans (congrArg τ (g.ordered.injective h₂).symm)
    exact fun h₁ => ⟨n,h₁,rfl⟩
  exact ⟨hp,(h.motion _ hp.le).1,(pass_zero h hp.le).mpr ⟨n,rfl,rfl⟩,
    fun t ht => (pass_zero h ht).trans (hi t),fun t ht => (h.contact t ht).trans (hi t)⟩

lemma Band.index (h : Band g (g.contact n)) :
    19563 ≤ n ∧ n ≤ 19720 := by
  obtain ⟨S⟩ := g.pull h.near.allowed
  have hx := unique_zero (n:=n) (report g S)
  have hh : Hit S.f (S.date n) := by
    rw [hit_eq]
    refine ⟨hx.1.le,fun u _ => ?_⟩
    rw [hx.2.2.1]
    exact norm_nonneg _
  obtain ⟨i,hi,h₁,h₂⟩ := h.interval.number S h.speed h.final.1 h.final.2 hh
  have he := S.dates.injective hi
  rw [he]
  exact ⟨h₁,h₂⟩

lemma Strip.physical (H : Strip g a b) :
    collisionSet φ a b = {k | k ∈ Icc a b ∧ k ∈ range g.contact} := by
  ext k
  constructor
  · rintro ⟨hk,D,f,h,t,_,ht,hz⟩
    obtain ⟨τ,g'⟩ := applies g (H k hk).near.allowed h
    obtain ⟨i,_,hi⟩ := (pass_zero g' ht).mp hz
    exact ⟨hk,i,hi.symm⟩
  rintro ⟨hk,i,rfl⟩
  obtain ⟨D,f,τ,h⟩ := realize g (g.index i).1
  have hh := unique_zero (n:=i) h
  exact ⟨hk,D,f,h.launch,τ i,hh.2.1,hh.1.le,hh.2.2.1⟩

end Tidal.Shooting.Moments

end ThreeBody.Space

module

public import ThreeBody.SpaceFlyoutStepsOptimum

/-! # Closest-pass classification for ordinary physical initial data -/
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
namespace Tidal.Shooting.Steps
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {n m i : ℕ} {φ : ℝ → ℝ} {s t r e p k a b R h c d : ℝ} {z w v : ℂ} {x y : E}
open Pass
variable {u v w : Pass} (g : Curve φ)

/-- Equality with the all-future infimum is a statement about actual time.
No constraint on regularity of that time is needed. -/
def Hit (f : ℝ → Triple3) (t : ℝ) := 0 ≤ t ∧ lengthAt f t = minimum f

structure Report (g : Curve φ) (k : ℝ) (D : Set ℝ) (f : ℝ → Triple3) (τ : ℕ → ℝ) :
    Prop extends g.Catalog k D f τ where
  exact : ∀ t, Hit f t ↔ ∃ n, t = τ n ∧ Slot g k n
  attained : (∃ t, Hit f t) ↔ g.tuned < k
  once : (∃! t, Hit f t) ↔ g.tuned < k ∧ k ∉ range (cut g)
  twice : (∃ s t, s < t ∧ Hit f s ∧ Hit f t) ↔ k ∈ range (cut g)
  switches : ∀ n, k = cut g n → ∀ t, Hit f t ↔ t = τ n ∨ t = τ (n+1)
  limit : minimum f = liminf (lengthAt f) atTop ↔ k ≤ g.tuned
  lower : k ≤ g.tuned → StrictAnti (fun n => lengthAt f (τ n)) ∧
    ∀ t ≥ 0, liminf (lengthAt f) atTop < lengthAt f t
  upper : g.tuned < k → ∃ n, (∀ m ≥ n, lengthAt f (τ m) < liminf (lengthAt f) atTop) ∧
      StrictMonoOn (fun m => lengthAt f (τ m)) (Ici n)
  compare : ∀ n m : ℕ, n < m →
    (lengthAt f (τ n) < lengthAt f (τ m) ↔ tie g (atIndex n) (atIndex m) < k) ∧
    (lengthAt f (τ n) = lengthAt f (τ m) ↔ k = tie g (atIndex n) (atIndex m)) ∧
    (lengthAt f (τ m) < lengthAt f (τ n) ↔ k < tie g (atIndex n) (atIndex m))

lemma hit_eq (F : Sweep p k) : Hit F.f = Closest F := by
  ext t
  exact ⟨fun h => (equal_time F h.1).mp h.2,fun h => ⟨h.1,(equal_time F h.1).mpr h⟩⟩

lemma report (F : Sweep (φ k) k) : Report g k F.D F.f F.date := by
  refine ⟨g.catalog F,?_,?_,?_,?_,?_,last_iff g F,fun h =>
    ⟨declining g F h,fun _ ht => floor g F h ht⟩,eventually_deeper g F,
    fun n m h => exchange g (u:=atIndex n) (v:=atIndex m) h F⟩
  · rw [hit_eq F]
    exact fun _ => closest_iff g F
  · rw [hit_eq F];exact Steps.attained g F
  · rw [hit_eq F];exact unique g F
  · rw [hit_eq F];exact tied g F
  rw [hit_eq F]
  exact fun _ h _ => two_dates g F h

lemma realize (hk : |k| ≤ 1/100) :
    ∃ D f τ, Report g k D f τ := by
  obtain ⟨F⟩ := g.pull hk
  exact ⟨_,_,_,report g F⟩

include g in
lemma from_launch (hk : |k| ≤ 1/100) (H : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f) :
    ∃ S : Sweep (φ k) k, S.D = D ∧ S.f = f := by
  have T : Trial (φ k) k D f := ⟨H,g.fast _,hk⟩
  obtain ⟨α,hα⟩ := T.exists_ray
  exact ⟨⟨D,f,α,T,hα⟩,rfl,rfl⟩

theorem applies (hk : |k| ≤ 1/100) (H : MaximalFlight mass initial (Tilt.velocity (φ k) k) D f) :
    ∃ τ, Report g k D f τ := by
  obtain ⟨F,rfl,rfl⟩ := from_launch g hk H
  exact ⟨_,report g F⟩

end Tidal.Shooting.Steps

end ThreeBody.Space

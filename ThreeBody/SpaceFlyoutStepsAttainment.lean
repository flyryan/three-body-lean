module

public import ThreeBody.SpaceFlyoutStepsNearest

/-! # Attainment, uniqueness, and ties of the global minimum -/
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

variable (F : Sweep (φ k) k)

theorem attained : (∃ t, Closest F t) ↔ g.tuned < k := by
  rw [←slot_iff g]
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,_,hn⟩ := (closest_iff g F).mp h
    exact ⟨n,hn⟩
  rintro ⟨n,hn⟩
  exact ⟨_,(at_date g F n).mpr hn⟩

theorem two_dates (hk : k = cut g n) :
    Closest F t ↔ t = F.date n ∨ t = F.date (n+1) := by
  rw [closest_iff g F]
  simp only [show ∀ m, Slot g k m ↔ m=n ∨ m=n+1 from fun m => hk ▸ slot_at g n]
  constructor
  · rintro ⟨m,rfl,rfl|rfl⟩ <;> simp
  exact fun h => h.elim (fun l => ⟨_,l,Or.inl rfl⟩) (fun r => ⟨_,r,Or.inr rfl⟩)

theorem tied : (∃ s t, s < t ∧ Closest F s ∧ Closest F t) ↔ k ∈ range (cut g) := by
  constructor
  · rintro ⟨s,t,hs,h₁,h₂⟩
    obtain ⟨m,rfl,hm⟩ := (closest_iff g F).mp h₁
    obtain ⟨n,rfl,hn⟩ := (closest_iff g F).mp h₂
    exact ⟨m,(slot_pair g hm hn (F.dates.lt_iff_lt.mp hs)).2.symm⟩
  rintro ⟨n,hn⟩
  exact ⟨_,_,F.dates (Nat.lt_succ_self n), (two_dates g F hn.symm).mpr (Or.inl rfl),
    (two_dates g F hn.symm).mpr (Or.inr rfl)⟩

theorem unique : (∃! t, Closest F t) ↔ g.tuned < k ∧ k ∉ range (cut g) := by
  rw [←tied g F,←attained g F]
  constructor
  · intro h
    refine ⟨h.exists,?_⟩
    rintro ⟨_,_,he,ha,hb⟩
    exact he.ne (h.unique ha hb)
  rintro ⟨⟨t,ht⟩,hh⟩
  refine ⟨t,ht,fun u hu => ?_⟩
  rcases lt_trichotomy u t with h|h|h
  · exact (hh ⟨u,t,h,hu,ht⟩).elim
  · exact h
  exact (hh ⟨t,u,h,ht,hu⟩).elim

/-- A collision is the unique closest event. At a tie both distances
are positive. -/
lemma positive_at_tie (hk : k ∈ range (cut g)) (ht : 0 ≤ t) :
    0 < lengthAt F.f t := by
  obtain ⟨n,hn⟩ := hk
  have hc := (at_date g F n).mpr (by rw [←hn];exact (slot_at g n).mpr (Or.inl rfl))
  apply lt_of_lt_of_le _ (hc.2 _ ht)
  apply lt_of_le_of_ne (norm_nonneg _) (Ne.symm ?_)
  intro he
  have hl := ((atIndex n).at_zero g F).mp he
  rw [nth_center g] at hl
  exact (interlace g n).2.ne (hn.trans hl)

end Tidal.Shooting.Steps

end ThreeBody.Space

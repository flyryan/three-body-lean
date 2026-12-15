module

public import ThreeBody.SpaceFlyoutPeriInverse
public import ThreeBody.SpatialTuneResults

/-! # Orientation and the side of the collision threshold -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi separation)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open Tidal.Shooting.Slow
namespace Tidal.Shooting.Depth
variable {D : Set ℝ} {f : ℝ → Triple3} {φ : ℝ → ℝ}
  {n m b : ℕ} {h j r H J R p k l q s t x y d e δ a A u v c : ℝ}
namespace Pass
variable (i : Pass) (g : Curve φ)

lemma spin_zero (hk : |k| ≤ 1/100) :
    i.spin (φ k) k = 0 ↔ k = i.center g := by
  obtain ⟨F⟩ := g.pull hk
  exact (i.peri F).contact.symm.trans (i.at_zero g F)

lemma final_center : final.center g = g.tuned :=
  ((final.spin_zero g g.result.1).mp g.result.2).symm

lemma nth_center (n : ℕ) : (atIndex n).center g = g.contact n :=
  (((atIndex n).spin_zero g (g.index n).1).mp (g.index n).2).symm

lemma positive (hk : |k| ≤ 1/100) : 0 < i.spin (φ k) k ↔ i.center g < k := by
  obtain ⟨F⟩ := g.pull hk
  rw [←(i.value F).sign]
  change 0 < i.map φ k ↔ _
  rw [←i.center_zero g]
  exact (i.strict g).lt_iff_lt (abs_le.mp (i.center_in g)) (abs_le.mp hk)

theorem negative (hk : |k| ≤ 1/100) : i.spin (φ k) k < 0 ↔ k < i.center g := by
  have hm := i.positive g hk
  have hn := i.spin_zero g hk
  rw [lt_iff_le_not_ge,←not_lt,←not_lt,lt_iff_le_not_ge (a:=k),←not_lt,←not_lt]
  grind

lemma left_floor (F : Sweep (φ k) k) (hb : k ≤ g.tuned) (ht : 0 ≤ t) :
    24/25 * final.distance F ≤ lengthAt F.f t := by
  have hl := g.always F ht
  rw [g.below hb] at hl
  have hh := (g.catalog F).late
  change 24/25*liminf (lengthAt F.f) atTop ≤ _
  nlinarith only [hl,hh.2.2.2,sq_nonneg (k-g.tuned)]

lemma forbid_other (F : Sweep (φ k) k) (ht : 0 ≤ t)
    (ho : ¬ Sundman.ordinary (F.f t)) :
    ∃ n, t = F.date n ∧ k = g.contact n := (g.catalog F).contact t ht |>.mp ho

theorem later_only (n : ℕ) (F : Sweep (φ k) k) (hk : k < g.contact n)
    (ht : 0 ≤ t) (hh : t ≤ F.date n) : Sundman.ordinary (F.f t) := by
  by_contra h
  obtain ⟨m,rfl,he⟩ := forbid_other g F ht h
  exact hk.not_ge (he.symm ▸ g.ordered.antitone (F.dates.le_iff_le.mp hh))

theorem earlier_only (n : ℕ) (F : Sweep (φ k) k) (hk : g.contact n < k)
    (ht : F.date n ≤ t) : Sundman.ordinary (F.f t) := by
  by_contra h
  obtain ⟨m,rfl,he⟩ := forbid_other g F ((F.date_pos n).le.trans ht) h
  exact hk.not_ge (he.symm ▸ g.ordered.antitone (F.dates.le_iff_le.mp ht))

end Pass

end Tidal.Shooting.Depth

end ThreeBody.Space

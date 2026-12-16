module

public import ThreeBody.SpatialWeighedScale

/-! # The exact number of adaptive observations at any fixed masses and gravity -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

def Minimum (M : Masses) (u₀ : Prior) (t : ℝ) (q : ℕ) :=
  IsLeast {m | ∃ p, Weighed.FiniteAt M u₀ t (query p) m} q ∧
  IsLeast {m | ∃ p, u₀.FirstList M t (query p) m} q

theorem optimal (h : ∀ m<u₀.rows.length, ∀ p, u₀.Ambiguous M t (query p) m) :
    u₀.Minimum M t u₀.rows.length := by
  have hu := sufficient M u₀ t
  refine ⟨⟨⟨_,hu⟩,?_⟩,⟨⟨_,easier hu⟩,?_⟩⟩
  · rintro m ⟨p,hp⟩
    exact le_of_not_gt fun hm => (h m hm p).infinite (easier hp)
  rintro m ⟨p,hp⟩
  exact le_of_not_gt fun hm => (h m hm p).infinite hp

/-- Fix the actual energy or angular momentum values, if supplied,
before choosing the common positive interval of observation dates. -/
theorem short (M : Masses) (hv : u₀.Valid) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u₀.Minimum M t u₀.rows.length := by
  obtain ⟨_,hl,hk⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  filter_upwards [lower hl hk hv] with t ht
  exact optimal fun m hm p => ht m hm _ (order_smooth p)

/-- For any prescribed positive date, data of the same type and the
same signs attain the lower bound. The scale factor is independent of
the protocol, the number of queries and their answers. -/
theorem prescribed (M : Masses) (hv : u₀.Valid) (hs : 0<s) :
    ∃ l : ℝ, 0<l ∧ (u₀.scale l).Minimum M s u₀.rows.length ∧
      ∀ m<u₀.rows.length, ∀ p, (u₀.scale l).Ambiguous M s (query p) m := by
  obtain ⟨_,hl,hk⟩ := positive_cube (show 0<9*gm M/2 by have := gm_pos M; positivity)
  obtain ⟨t,ht,h⟩ := ((eventually_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)).and
    (lower hl hk hv)).exists
  obtain ⟨l,hL,he⟩ := Similarity.scale_exists hs ht
  have hh : ∀ m<u₀.rows.length, ∀ p, (u₀.scale l).Ambiguous M s (query p) m :=
    fun m hm p => rescale hL hs he (h m hm _ (order_pull p))
  exact ⟨l,hL,by rw [←rows_scale u₀ hL];apply optimal; rwa [rows_scale _ hL],hh⟩

/-- With the masses and gravity known six coefficients are necessary
and sufficient. This remains sharp with a promise of an all-time orbit,
nonzero angular momentum and an exact time to first collision. -/
theorem six (M : Masses) (hs : 0<s) :
    Minimum M ⟨none,none⟩ s 6 ∧
      ∀ m<6, ∀ p, Ambiguous M ⟨none,none⟩ s (query p) m := by
  obtain ⟨_,_,hm,h⟩ := prescribed M (u₀:=⟨none,none⟩) (by simp [Valid]) hs
  exact ⟨hm,h⟩

theorem five_at_zero_energy (M : Masses) (hs : 0<s) :
    Minimum M ⟨some 0,none⟩ s 5 := by
  obtain ⟨_,_,h,_⟩ := prescribed M (u₀:=⟨some 0,none⟩) (by simp [Valid]) hs
  simpa [scale,rows] using h

theorem four_at_zero_spin (M : Masses) (hs : 0<s) :
    Minimum M ⟨none,some 0⟩ s 4 := by
  obtain ⟨_,_,h,_⟩ := prescribed M (u₀:=⟨none,some 0⟩) (by simp [Valid]) hs
  simpa [scale,rows] using h

theorem three_at_both_zero (M : Masses) (hs : 0<s) :
    Minimum M ⟨some 0,some 0⟩ s 3 := by
  obtain ⟨_,_,h,_⟩ := prescribed M (u₀:=⟨some 0,some 0⟩) (by simp [Valid]) hs
  simpa [scale,rows] using h

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

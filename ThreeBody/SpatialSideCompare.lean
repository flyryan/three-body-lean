module

public import ThreeBody.SpatialSideExact

/-! # An exact comparison that rejects invalid launches -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

namespace Exact

variable {P₀ V₀ Q₀ W₀ : List3}

theorem result_cast (S T X Y : List3) :
    result S T X Y = compareData (input (lift S) (lift T)) (input (lift X) (lift Y)) := by
  have he : Function.Injective (fun x : ℚ => (x:ℝ)) := Rat.cast_injective
  rw [←terms_cast,←terms_cast,compare_map he,result]

/-- With rational coordinates the same calculation works for every choice of
positive masses and gravity shared by the two motions. -/
theorem correct (H : MaximalFlight M (lift P₀) (lift V₀) D f)
    (K : MaximalFlight M (lift Q₀) (lift W₀) F g) (ho : valid P₀) (hp : valid Q₀) :
    Verdict D F f g (result P₀ V₀ Q₀ W₀) := by
  rw [result_cast]
  exact real_verdict H K ((valid_iff _).mp ho) ((valid_iff _).mp hp)

theorem complete (H : MaximalFlight M (lift P₀) (lift V₀) D f)
    (K : MaximalFlight M (lift Q₀) (lift W₀) F g) (ho : valid P₀) (hp : valid Q₀) :
    result P₀ V₀ Q₀ W₀ = none ↔ History D F f g :=
  (correct H K ho hp).iff_history H

theorem exists_motion (M : Masses) (ho : valid P₀) (hp : valid Q₀) (V₀ W₀ : List3) :
    ∃ D F f g, MaximalFlight M (lift P₀) (lift V₀) D f ∧
      MaximalFlight M (lift Q₀) (lift W₀) F g ∧ Verdict D F f g (result P₀ V₀ Q₀ W₀) := by
  obtain ⟨D,f,H⟩ := spatial M _ (lift V₀) ((valid_iff _).mp ho)
  obtain ⟨F,g,K⟩ := spatial M _ (lift W₀) ((valid_iff _).mp hp)
  exact ⟨D,F,f,g,H,K,correct H K ho hp⟩

/-- Check the input before comparing. -/
def run (P V Q W : List3) : Except String (Option ℕ) :=
  if valid P ∧ valid Q then .ok (result P V Q W)
  else .error "Two bodies occupy the same initial position."

theorem run_ok {out : Option ℕ} (M : Masses) (ok : run P₀ V₀ Q₀ W₀ = .ok out) :
    ∃ D F f g, MaximalFlight M (lift P₀) (lift V₀) D f ∧
      MaximalFlight M (lift Q₀) (lift W₀) F g ∧ Verdict D F f g out := by
  unfold run at ok
  split at ok
  · rename_i h
    cases ok
    exact exists_motion M h.1 h.2 _ _
  cases ok

end Exact

end ThreeBody.Space.Sides

module

public import ThreeBody.SpaceSharedJoint

/-! # Reuse memoized precisions at the initial state and the table refinements -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures

def roundUp (k : ℕ) := ((k+31)/32)*32

lemma roundUp_spec (k : ℕ) : k ≤ roundUp k ∧ roundUp k < k+32 ∧ roundUp k % 32 = 0 := by
  unfold roundUp
  omega

lemma noise_down (h : k ≤ m) : (Search.noise m:ℝ) ≤ (Search.noise k:ℝ) := by
  rw [cast_noise,cast_noise]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

def aligned (P : Plan) (d₀ : Input) (h : ∀ i, Readable (d₀.seed i)) : Point :=
  let k := roundUp (terms P + 1)
  ⟨input (fun i => approx (d₀.seed i) (h i) k)⟩

theorem aligned_ok (P : Plan) (hd : Describes d₀ M e (width M e) I)
    (h : ∀ i, Readable (d₀.seed i)) :
    ‖I - (aligned P d₀ h).real‖ ≤ noise P := by
  have h₀ (i : Coord) :
      |sample I i - ((output (aligned P d₀ h).data i:ℚ):ℝ)| ≤ (Search.noise (terms P+1):ℝ) := by
    simp only [aligned,Circuit.output_input]
    exact ((hd.seed i).accurate _ _).trans (noise_down (roundUp_spec _).1)
  refine (Point.error (Search.noise_pos _).le h₀).trans_eq ?_
  rw [noise,cast_noise,pow_succ]
  ring

end Shared
end Horizon

end ThreeBody.Space

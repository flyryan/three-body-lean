module

public import ThreeBody.SpaceSharedShift

/-! # Moving the search origin using only one direction of propagation -/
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

variable {g : Feed}

/-- To move through j half steps we generate just j tables. No Taylor
coefficients at the destination are needed for this preparation. -/
def travel (P : Plan) (g : Feed) (p : Point) (back : Bool) : ℕ → Point × ℕ × ℕ
  | 0 => (p,0,0)
  | j+1 =>
    let w := g p
    let l := extend P g back (p,w.1) j
    (update P back (entry l.pages j).2,w.1.size+l.vectors,w.2+l.runs)

theorem travel_count (hs : Supplies P M e g.rows) (hr : ∀ q, 1 ≤ (g q).2)
    (p : Point) (back : Bool) (j : ℕ) :
    (travel P g p back j).2.1 = j * terms P ∧ j ≤ (travel P g p back j).2.2 := by
  cases j with
  | zero => simp [travel]
  | succ j =>
    have h := extend_counts hs hr back (p,(g p).1) j
    simp only [travel,h.1,show (g p).1.size = terms P from hs.size p]
    exact ⟨by ring,by have := hr p; have := h.2; omega⟩

lemma travel_end (P : Plan) (g : Feed) (p : Point) (back : Bool) (j : ℕ) :
    (travel P g p back j).1 = (((program P p g.rows).build j).page back j).1 := by
  cases j with
  | zero => rw [Driver.start_eq]; rfl
  | succ j =>
    rw [travel, Driver.jump_eq _ _ (Nat.lt_succ_self j),
      Driver.prefix_entry _ _ (Nat.le_succ j)]
    simp only [extend_eq]
    rfl

/-- The parameter s is the meter reading at the beginning of travel. -/
theorem travel_ok (H : Run M e z) (hs : Supplies P M e g.rows)
    (hp : ‖globe M e z s - p.real‖ ≤ noise P) (back : Bool) (hj : j ≤ P.steps) :
    ‖globe M e z (s + Steps.center (width M e) back j) - (travel P g p back j).1.real‖ ≤
       (1/2:ℝ)^P.bits := by
  have ha := hs.accurate hp
  have h := ha.shift_center H back hj
  rw [Cache.real_page,realPage,Driver.prefix_entry _ _ hj] at h
  rw [travel_end,Driver.prefix_entry _ _ (le_refl j)]
  exact ((block_dev _).trans h).trans ((allowance_bound (hj.trans (Nat.le_succ _)) _).le.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)))

/-- After this preparatory leg, the subsequent solver receives its full
starting error allowance, including uncertainty in the new center. -/
def preparation (P : Plan) (m : ℕ) : Plan := ⟨m,0,terms P⟩

theorem travel_from_zero (H : Run M e z) (hs : Supplies (preparation P m) M e g.rows)
    (hp : p.real = pack (z 0) 0) (back : Bool) :
    ‖globe M e z (Steps.center (width M e) back m) -
      (travel (preparation P m) g p back m).1.real‖ ≤ noise P := by
  have ha : ‖globe M e z 0 - p.real‖ ≤ noise (preparation P m) := by
    rw [H.globe_zero,hp,sub_self,norm_zero]
    exact (noise_pos _).le
  have h := travel_ok H hs ha back (show m ≤ (preparation P m).steps from le_rfl)
  rw [zero_add] at h
  exact h

end Shared
end Horizon

end ThreeBody.Space

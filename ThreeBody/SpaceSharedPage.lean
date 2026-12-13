module

public import ThreeBody.SpaceSharedAccuracy

/-! # Sufficient tolerances for stored coefficients and every use of a page -/
@[expose] public section
noncomputable section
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

variable {C : Cache Sphere} {a : Driver Sphere} {w : Array Sphere}

def row (w : Array Sphere) (k : ℕ) : Sphere := w[k]?.getD 0
def evaluate (w : Array Sphere) (u : ℝ) := partialState (row w) u w.size

/-- An error budget per 26-entry coefficient. This leaves half of the
available error for evaluating the polynomial at a chosen argument. -/
structure Precise (P : Plan) (M : Masses) (e : ℝ) (B : Sphere) (w : Array Sphere) : Prop where
  size : w.size = terms P
  coeff : ∀ k < terms P, ‖coeffs M e (shrink B) k - row w k‖ ≤ noise P / 4

lemma Precise.value (hw : Precise P M e B w) (hu : |u| ≤ 1/2) :
    ‖advance M e (terms P) u B - evaluate w u‖ ≤ noise P / 2 := by
  rw [advance,evaluate,hw.size,partialState,partialState,← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  refine le_trans (b := ∑ k ∈ Finset.range (terms P), (1/2:ℝ)^k * (noise P/4)) ?_ ?_
  · apply Finset.sum_le_sum
    intro k hk
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu k)
      (hw.coeff k (Finset.mem_range.mp hk)) (norm_nonneg _) (by positivity)
  rw [← Finset.sum_mul]
  have h : ∑ k ∈ Finset.range (terms P), (1/2:ℝ)^k ≤ 2 := by
    linarith only [geom_sum_mul (1/2:ℝ) (terms P),
      show (0:ℝ) ≤ (1/2)^terms P by positivity]
  have hp := noise_pos P
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ noise P/4)).trans_eq (by ring)

lemma Precise.combine (hw : Precise P M e B w) (hu : |u| ≤ 1/2)
    (he : ‖evaluate w u - A‖ ≤ noise P / 2) :
    ‖advance M e (terms P) u B - A‖ ≤ noise P :=
  (norm_sub_le_norm_sub_add_norm_sub _ (evaluate w u) _).trans
    ((add_le_add (hw.value hu) he).trans_eq (by ring))

/-- Sufficient local checks. They only concern the arrays actually built. -/
structure Fine (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (a : Driver Sphere) : Prop where
  start : ∀ back, ‖I - a.start back‖ ≤ noise P
  tab : ∀ back, ∀ j ≤ P.steps,
    let p := (a.build P.steps).page back j
    Precise P M e p.1 p.2
  jump : ∀ back, ∀ j < P.steps,
    let w := ((a.build P.steps).page back j).2
    ‖evaluate w (Steps.turn back) - a.jump back j w‖ ≤ noise P/2
  read : ∀ back, ∀ j ≤ P.steps, ∀ k < P.nodes+4,
    |(left P.nodes k:ℝ)| ≤ 1/2 →
    let w := ((a.build P.steps).page back j).2
    ‖evaluate w (left P.nodes k) - a.observe back j w k‖ ≤ noise P/2

theorem Fine.allowed (hf : Fine P M e I a) : Allowed P M e I a := by
  refine ⟨fun back j hj => (hf.tab back j hj).size,?_,?_,?_⟩
  · intro back
    rw [Driver.start_eq]
    exact hf.start back
  · intro back j hj
    rw [Driver.jump_eq _ _ hj]
    exact (hf.tab back j hj.le).combine (turn_size back).le (hf.jump back j hj)
  intro back j hj k hk hu
  exact (hf.tab back j hj).combine hu (hf.read back j hj k hk hu)

def reference (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) : Driver Sphere where
  start _ := I
  series _ _ B := Array.ofFn fun k : Fin (terms P) => coeffs M e (shrink B) k
  jump back _ w := evaluate w (Steps.turn back)
  observe _ _ w k := evaluate w (left P.nodes k)

theorem reference_fine (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) :
    Fine P M e I (reference P M e I) := by
  have hp := noise_pos P
  have hh : 0 ≤ noise P / 2 := by positivity
  refine ⟨?_,?_,?_,?_⟩
  · intro back
    simp only [reference,sub_self,norm_zero]
    exact hp.le
  · intro back j hj
    dsimp only
    rw [Driver.series_eq _ _ hj]
    refine ⟨Array.size_ofFn,?_⟩
    intro k hk
    simp only [reference,row,Array.getElem?_ofFn,dite_eq_left hk,Option.getD_some,
      sub_self,norm_zero]
    positivity
  · intro back j hj
    simp only [reference,sub_self,norm_zero]
    exact hh
  intro back j hj k hk hu
  simp only [reference,sub_self,norm_zero]
  exact hh

lemma reference_allowed (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) :
    Allowed P M e I (reference P M e I) :=
  (reference_fine _ _ _ _).allowed

end Shared
end Horizon

end ThreeBody.Space

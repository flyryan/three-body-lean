module

public import ThreeBody.SpaceReadOffset
public import ThreeBody.SpaceSharedAlong

/-! # Preparing a finite ordinary start across multiple Taylor steps -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

open Horizon (Plan)
variable {a : Example} {P : Plan} {back : Bool} {h : Genuine a} {tol target : ℚ}

lemma Genuine.pages (h : Genuine a) (c : Circuit.Plan) : ReadyPages c a.seed.input := by
  obtain ⟨_,_,hm⟩ := h
  exact readyPages _ (Seed.describes hm.spec)

def tables (P : Plan) (c : Circuit.Plan) (a : Example) (h : Genuine a) :=
  batch P c a.seed.input (h.pages c)

lemma Model.tables_ok (hm : Model a e z) (P : Plan) (c : Circuit.Plan) (h : Genuine a) :
    Supplies P a.sys.physical e (tables P c a h).rows :=
  batch_supplies P (Seed.describes hm.spec) _

/-- The outward leg uses the direction opposite to the subsequent query
direction. The physical clock remains absolute throughout both legs. -/
def retreat (P : Plan) (c : Circuit.Plan) (a : Example) (h : Genuine a)
    (back : Bool) (j : ℕ) :=
  travel (preparation P j) (tables (preparation P j) c a h) a.seed.initial (!back) j

theorem Model.retreat_ok (hm : Model a e z) (P : Plan) (c : Circuit.Plan) (h : Genuine a)
    (back : Bool) (j : ℕ) :
    ‖globe a.sys.physical e z (Steps.center (width a.sys.physical e) (!back) j) -
      (retreat P c a h back j).1.real‖ ≤ Horizon.Shared.noise P :=
  travel_from_zero hm.run (hm.tables_ok _ c h) (Point.exact hm.spec.2) _

theorem Model.retreat_count (hm : Model a e z) (P : Plan) (c : Circuit.Plan) (h : Genuine a)
    (back : Bool) (j : ℕ) :
    (retreat P c a h back j).2.1 = j * Horizon.Shared.terms (preparation P j) ∧
    j ≤ (retreat P c a h back j).2.2 :=
  travel_count (hm.tables_ok _ c h) (batch_runs _ _) _ _ _

/-- At 21 half steps the estimate 9/16 per step still fits inside 12
widths. The only singularity in this entire interval is the one at zero. -/
lemma center_bound {δ : ℝ} (hd : 0 < δ) (back : Bool) (hj : j ≤ 21) :
    |Steps.center δ back j| ≤ 12 * δ := by
  have hp : |Steps.pitch δ| ≤ 9 / 16 * δ :=
    Steps.half_short hd (by norm_num)
  rw [Steps.center_eq]
  have hj' : (j:ℝ) ≤ 21 := by exact_mod_cast hj
  have hm := mul_le_mul hj' hp (abs_nonneg _) (by norm_num)
  cases back <;> simp only [Bool.false_eq_true,ite_true,ite_false,abs_neg,abs_mul,
    Nat.abs_cast] <;> linarith

theorem Model.center_ordinary (hm : Model a e z) (back : Bool) (hj : j ≤ 21) :
    Sundman.ordinary (orbit a.sys.physical e z
      (stamp (globe a.sys.physical e z (Steps.center (width a.sys.physical e) back j)))) ↔
      j ≠ 0 := by
  have hd := width_pos a.sys.physical e
  rw [hm.ordinary (center_bound hd back hj)]
  have hn := (Steps.pitch_pos hd).ne'
  cases back <;> simp [Steps.center_eq,hn]

end Reading

end ThreeBody.Space

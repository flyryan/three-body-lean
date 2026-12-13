module

public import ThreeBody.SpaceSharedBatch

/-! # A single bidirectional cache answers the whole time window -/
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
variable {S : Store} {d : Problem} {y₀ : Search.Positions} {R₀ : ℝ}

/-- Instrument one attempt at one working precision. -/
def pricedAttempt (c : Circuit.Plan) (d₀ : Input) (m k j : ℕ) :
    Option (Array Point) × ℕ :=
  let n := bitDepth k j
  let f : Name → Ball := fun v => v n
  let a := input (f ∘ d₀.seed)
  let q := Circuit.priced c (binaryOps n) (mapParams f d₀.params) a (m-1)
  let t : Table Ball := ⟨a,q.1.state⟩
  (if precise t m n k then some (takeTable t m n) else none,q.2.1+q.2.2)

lemma pricedAttempt_eq (c : Circuit.Plan) (d₀ : Input) (m k j : ℕ) :
    pricedAttempt c d₀ m k j = (probeTable c d₀ m k j,Circuit.totalOps c (m-1)) := by
  simp only [pricedAttempt,Circuit.priced_eq]
  rfl

/-- The table returned by the adaptive search is the successful one.
The cost sums the actual recurrence sweeps over its entire trial range. -/
theorem sampleTable_cost (h : Ready c d₀) (m k : ℕ) :
    let r := sampleTable c d₀ h m k
    (pricedAttempt c d₀ m k (r.2-1)).1 = some r.1 ∧
    ∑ j ∈ Finset.range r.2, (pricedAttempt c d₀ m k j).2 = r.2 * Circuit.totalOps c (m-1) := by
  simp only [pricedAttempt_eq,sampleTable_runs,Nat.add_sub_cancel,Finset.sum_const,
    Finset.card_range,smul_eq_mul,and_true]
  exact (seekValue (probeTable c d₀ m k) (h m k) 0 (Nat.zero_le _)).property.1

theorem store_success (h : d.Valid)
    (hs : (d.system h).physical.angular (Search.realize d.X) (Search.realize d.V) x y ≠ 0)
    (hp : Suitable P (d.system h).physical (Search.realize d.X) (Search.realize d.V)
      x y (chart d h) R₀ tol) (c : Circuit.Plan) :
    ∃ S, buildStore P c d = some S ∧ S.vectors = uniqueCost P ∧
      2*P.steps + 1 ≤ S.runs ∧
      ∀ target : ℚ, |(target:ℝ)| ≤ |R₀| →
        ∃ y₀, readStore P S d target tol = some y₀ ∧
          ∀ D f, d.Flight h D f →
            (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  obtain ⟨S,hS,hr,ha,hv,hp'⟩ := built h P c
  refine ⟨S,hS,hv,hp',fun target ht => ?_⟩
  have ho := lookup_complete (chart_covers h) hs hp ha ht
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp ho
  have hh : readStore P S d target tol = some (absolute d target w.2.1) := by
    rw [readStore,fastQuery_eq hr]
    rw [←lookup,hw,Option.map_some]
  obtain ⟨_,he⟩ := readStore_ok hS hh
  exact ⟨_,hh,he⟩

theorem store_window (h : d.Valid) (hs : d.spin h = true) (R₀ : ℝ) (he : 0 < tol) :
    ∃ x y : E,
      let M := (d.system h).physical
      let X := Search.realize d.X
      let V := Search.realize d.V
      let P := flightBudget M X V x y (chart d h) R₀ tol
      M.angular X V x y ≠ 0 ∧ ∀ c : Circuit.Plan,
        ∃ S, buildStore P c d = some S ∧ S.vectors = uniqueCost P ∧
          2*P.steps + 1 ≤ S.runs ∧
          ∀ target : ℚ, |(target:ℝ)| ≤ |R₀| →
            ∃ y₀, readStore P S d target tol = some y₀ ∧
              ∀ D f, d.Flight h D f →
                (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  obtain ⟨x,y,hxy⟩ := d.spin_ok h hs
  rw [fromTrio_ok,fromTrio_ok] at hxy
  have hε : 0 < (tol:ℝ) := by exact_mod_cast he
  exact ⟨x,y,hxy,store_success h hxy (suitable (chart_covers h) hxy R₀ hε)⟩

end Shared
end Horizon

end ThreeBody.Space

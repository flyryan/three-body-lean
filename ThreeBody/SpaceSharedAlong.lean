module

public import ThreeBody.SpaceSharedTravel

/-! # Testing absolute times on one side of an arbitrary starting point -/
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

variable {g : Feed} {w₀ : Ticket P Point}

/-- A caller specifying a direction can reuse a single chain for positive,
negative and zero target times, with an arbitrary clock origin. -/
def alongLine (P : Plan) (g : Feed) (p : Point) (back : Bool) : Store :=
  let w := g p
  let a := extend P g back (p,w.1) P.steps
  ⟨⟨a.pages,a.pages,fun _ _ t k => evalRat t (left P.nodes k)⟩,
    w.1.size+a.vectors,w.2+a.runs⟩

lemma along_cache (P : Plan) (g : Feed) (p : Point) (back : Bool) :
    (alongLine P g p back).cache = ((program P p g.rows).build P.steps).only back := by
  rw [alongLine,Cache.only,Driver.build_line]
  simp only [extend_eq]
  rfl

theorem along_count (hs : Supplies P M e g.rows) (hr : ∀ q, 1 ≤ (g q).2)
    (p : Point) (back : Bool) :
    (alongLine P g p back).vectors = (P.steps+1)*terms P ∧
      P.steps+1 ≤ (alongLine P g p back).runs := by
  have h := extend_counts hs hr back (p,(g p).1) P.steps
  simp only [alongLine,h.1,show (g p).1.size = terms P from hs.size p]
  exact ⟨by ring,by have := hr p; have := h.2; omega⟩

def findAlong (P : Plan) (C : Cache Point) (back : Bool) (target tol : ℚ) :=
  (shortlistClock P C back target).1.find? (tryTicket target tol)

lemma findAlong_only (P : Plan) (p : Point) (g : Feed) (back : Bool) (target tol : ℚ) :
    findAlong P (alongLine P g p back).cache back target tol =
      findAlong P ((program P p g.rows).build P.steps) back target tol := by
  rw [findAlong,findAlong,along_cache,shortlistClock_eq (program_only_reads _ _ _ _ _),
    shortlistClock_eq (program_reads _ _ _ _),shortlist_only]

lemma findAlong_pass (hC : Reads P C)
    (hv : findAlong P C back target tol = some w₀) :
    ∃ v : Trial P, v.1 = back ∧ C.ticket v = w₀ ∧ Pass target tol C.real v := by
  rw [findAlong,shortlistClock_eq hC] at hv
  have he := (ticket_iff target tol w₀).mp (List.find?_some hv)
  have hm := List.mem_of_find?_eq_some hv
  obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hm
  exact ⟨v,narrow_side hv',rfl,he⟩

theorem along_ok (H : Run M e z) (hs : Supplies P M e g.rows)
    (hp : ‖globe M e z s - p.real‖ ≤ noise P)
    (hv : findAlong P (alongLine P g p back).cache back target tol = some w₀) :
    (target:ℝ) ∈ lifetime M e z ∧
      ‖orbit M e z target - projected M w₀.2.1.real‖ < (tol:ℝ) := by
  rw [findAlong_only] at hv
  obtain ⟨v,_,rfl,he⟩ := findAlong_pass (program_reads _ _ _ _) hv
  exact (hs.accurate hp).shift_sound H he

end Shared
end Horizon

end ThreeBody.Space

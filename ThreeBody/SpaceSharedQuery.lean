module

public import ThreeBody.SpaceSharedTest

/-! # Executable four-bracket position search, with correctness for every successful run -/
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

variable {w₀ : Ticket P Point} {R₀ : ℝ}

def directionRat (target : ℚ) := decide (target < 0)

def queryRat (P : Plan) (C : Cache Point) (target : ℚ) :=
  shortlist P C (directionRat target) (compareRat P target)

def lookup (P : Plan) (C : Cache Point) (target tol : ℚ) :=
  (queryRat P C target).1.find? (tryTicket target tol)

lemma directionRat_eq (target : ℚ) : directionRat target = direction target := by
  apply Bool.eq_iff_iff.mpr
  simp [directionRat,direction]

lemma queryRat_count (P : Plan) (C : Cache Point) (target : ℚ) :
    (queryRat P C target).1.length = 4 ∧ (queryRat P C target).2 = comparisons P :=
  shortlist_count _ _ _ _

lemma queryRat_eq (P : Plan) (C : Cache Point) (target : ℚ) :
    (queryRat P C target).1.map realTicket = (query P C.real target).1 := by
  have he : select P C (directionRat target) (compareRat P target) =
      select P C.real (direction target) (compareAt P target) := by
    simp only [select,compareRat_eq,directionRat_eq,Cache.real_page,Cache.real_node,realPage]
  simp only [queryRat,query,shortlist,he,List.map_map]
  rfl

lemma lookup_only (P : Plan) (C : Cache Point) (target tol : ℚ) :
    lookup P (C.only (directionRat target)) target tol = lookup P C target tol := by
  rw [lookup,lookup,queryRat,queryRat,shortlist_only]

theorem lookup_sound (H : MaximalFlight M X V D f) (hi : Covers i X)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C.real)
    (hv : lookup P C target tol = some w₀) :
    (target:ℝ) ∈ D ∧
      ‖f target - roundedPosition M X V target w₀.2.1.real‖ < (tol:ℝ) := by
  unfold lookup at hv
  have hw := List.mem_of_find?_eq_some hv
  have he := (ticket_iff target tol w₀).mp (List.find?_some hv)
  have hr : realTicket w₀ ∈ (query P C.real target).1 := by
    rw [←queryRat_eq]
    exact List.mem_map.mpr ⟨w₀,hw,rfl⟩
  change realTicket w₀ ∈ List.map C.real.ticket
    (select P C.real (direction target) (compareAt P target)).1 at hr
  obtain ⟨v,_,heq⟩ := List.mem_map.mp hr
  change (target:ℝ) ∈ D ∧
    ‖f target - roundedPosition M X V target (realTicket w₀).2.1‖ < (tol:ℝ)
  rw [←heq] at he ⊢
  exact physical (v := v) H hi hC he

theorem lookup_complete (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i R₀ tol)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C.real)
    (ht : |(target:ℝ)| ≤ |R₀|) : (lookup P C target tol).isSome = true := by
  obtain ⟨w,hw,hv⟩ := each_target hi h hp hC ht
  rw [← queryRat_eq] at hw
  obtain ⟨w',hw',rfl⟩ := List.mem_map.mp hw
  exact List.find?_isSome.mpr ⟨w',hw',(ticket_iff _ _ _).mpr hv⟩

end Shared
end Horizon

end ThreeBody.Space

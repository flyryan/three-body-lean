module

public import ThreeBody.SpaceSharedSolution
public import ThreeBody.SpaceSearchRead

/-! # Exact recovery of rational barycentric positions from a passing endpoint -/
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

def Point.positions (p : Point) (r₂ r₃ : ℚ) : Search.Positions :=
  let v := output p.data
  Search.recenter r₂ r₃ (Search.gapAt v 0) (fun i => -Search.gapAt v 2 i)

lemma Point.positions_eq (p : Point) {r₂ r₃ : ℚ}
    (h₂ : (r₂:ℝ) = M.m₂/M.total) (h₃ : (r₃:ℝ) = M.m₃/M.total) :
    Search.realize (p.positions r₂ r₃) = projected M p.real := by
  have hn (x : Search.Point) : Search.point (fun i => -x i) = -Search.point x := by
    ext
    simp [Search.point]
  simp only [positions,Search.realize_recenter,hn,Search.point_gap,h₂,h₃]
  let q := p.real.2.2⁻¹ • p.real.1
  let a := Q q.1.1
  let b := -Q q.1.2.2
  let c := (M.m₂/M.total) • a + (M.m₃/M.total) • b
  have he : c = M.center (0,a,b) := by
    simp only [c,Masses.center,smul_zero,zero_add,div_eq_mul_inv]
    module
  change (-c,a-c,b-c) = ((0:E),a,b) - (M.center (0,a,b),M.center (0,a,b),M.center (0,a,b))
  rw [he]
  simp only [Prod.mk_sub_mk,zero_sub]

/-- Soundness also applies to a lifted orbit started exactly at binary contact. -/
theorem lookup_orbit (H : Run M e z)
    (hC : Accurate P M e (pack (z 0) 0) C.real) {w₀ : Ticket P Point}
    (hv : lookup P C target tol = some w₀) {r₂ r₃ : ℚ}
    (h₂ : (r₂:ℝ) = M.m₂/M.total) (h₃ : (r₃:ℝ) = M.m₃/M.total) :
    (target:ℝ) ∈ lifetime M e z ∧
      ‖orbit M e z target - Search.realize (w₀.2.1.positions r₂ r₃)‖ < (tol:ℝ) := by
  rw [Point.positions_eq _ h₂ h₃]
  unfold lookup at hv
  have hw := List.mem_of_find?_eq_some hv
  have he := (ticket_iff target tol w₀).mp (List.find?_some hv)
  have hr : realTicket w₀ ∈ (query P C.real target).1 := by
    rw [←queryRat_eq]
    exact List.mem_map.mpr ⟨w₀,hw,rfl⟩
  change realTicket w₀ ∈ List.map C.real.ticket
    (select P C.real (direction target) (compareAt P target)).1 at hr
  obtain ⟨v,_,heq⟩ := List.mem_map.mp hr
  change (target:ℝ) ∈ lifetime M e z ∧
    ‖orbit M e z target - projected M (realTicket w₀).2.1‖ < (tol:ℝ)
  rw [←heq] at he ⊢
  exact hC.sound (v := v) H he

end Shared
end Horizon

end ThreeBody.Space

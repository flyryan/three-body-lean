module

public import ThreeBody.SpaceSharedQuery

/-! # From computable inputs to the materialized rational cache and physical queries -/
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
variable {a : Driver Point} {seed : Point} {supply : Point → Array Point}
  {w₀ : Ticket P Point} {R₀ : ℝ}

structure Feasible (P : Plan) (c : Circuit.Plan) (d₀ : Input) : Prop where
  seed : ∀ i, Readable (d₀.seed i)
  pages : ∀ p, CanRead P c (reload d₀ p)

theorem feasible (P : Plan) (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I) :
    Feasible P c d₀ :=
  ⟨fun i => (hd.seed i).readable,fun p => canRead P c (reload_ok hd p)⟩

/-- All control flow is executable. The witness of termination is erased. -/
def solver (P : Plan) (c : Circuit.Plan) (d₀ : Input) (h : Feasible P c d₀) :=
  program P (seedOf P d₀ h.seed) (fun p => (allPages P c d₀ h.pages p).1)

structure Works (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (a : Driver Point) : Prop where
  accurate : Accurate P M e I (a.build P.steps).real
  full : a.counted P.steps = (a.build P.steps,cost P)
  half : ∀ back, a.single back P.steps = ((a.build P.steps).only back,(P.steps+1)*terms P)

theorem Supplies.works (hs : Supplies P M e supply) (h₀ : ‖I - seed.real‖ ≤ noise P) :
    Works P M e I (program P seed supply) :=
  ⟨hs.accurate h₀,(hs.price seed).1,(hs.price seed).2⟩

theorem solver_ok (P : Plan) (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I)
    (h : Feasible P c d₀) : Works P M e I (solver P c d₀ h) :=
  (allPages_ok P c hd h.pages).works (seedOf_ok P hd h.seed)

def oneWay (P : Plan) (a : Driver Point) (target tol : ℚ) :=
  let out := a.single (directionRat target) P.steps
  (lookup P out.1 target tol,out.2)

theorem Works.oneWay_eq (ha : Works P M e I a) (target tol : ℚ) :
    Shared.oneWay P a target tol =
      (lookup P (a.build P.steps) target tol,(P.steps+1)*terms P) := by
  simp only [Shared.oneWay,ha.half,lookup_only]

theorem Works.answer (ha : Works P M (M.energyOf X V) (starting M X V i) a)
    (H : MaximalFlight M X V D f) (hi : Covers i X)
    (hv : (oneWay P a target tol).1 = some w₀) :
    (target:ℝ) ∈ D ∧ ‖f target - roundedPosition M X V target w₀.2.1.real‖ < (tol:ℝ) := by
  rw [ha.oneWay_eq] at hv
  exact lookup_sound H hi ha.accurate hv

/-- The guaranteed plan does not need contact detection. The equality of
one-way and two-way outputs holds for any plan, even an unsuccessful one. -/
theorem Works.guarantee (ha : Works P M (M.energyOf X V) (starting M X V i) a)
    (H : MaximalFlight M X V D f) (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i R₀ tol) (ht : |(target:ℝ)| ≤ |R₀|) :
    ∃ w : Ticket P Point, lookup P (a.counted P.steps).1 target tol = some w ∧
      oneWay P a target tol = (some w,(P.steps+1)*terms P) ∧
      (target:ℝ) ∈ D ∧ ‖f target - roundedPosition M X V target w.2.1.real‖ < (tol:ℝ) := by
  have hs := lookup_complete hi h hp ha.accurate ht
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
  rw [ha.full,ha.oneWay_eq]
  exact ⟨w,hw,by rw [hw],lookup_sound H hi ha.accurate hw⟩

end Shared
end Horizon

end ThreeBody.Space

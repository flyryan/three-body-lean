module

public import ThreeBody.SpaceSharedHorner

/-! # Transferring actual stored rational pages to the physical error theorem -/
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

noncomputable def realPage (p : Page Point) : Page Sphere := (p.1.real, values p.2)

noncomputable def Cache.real (C : Cache Point) : Cache Sphere :=
  ⟨C.forward.map realPage,C.reverse.map realPage,fun back j _ k => (C.node back j k).real⟩

lemma Cache.real_line (C : Cache Point) (back : Bool) :
    C.real.line back = (C.line back).map realPage := by
  cases back <;> rfl

lemma Cache.real_page (C : Cache Point) (back : Bool) (j : ℕ) :
    C.real.page back j = realPage (C.page back j) := by
  rw [Cache.page,Cache.page,real_line,entry,entry,Array.getElem?_map]
  have he : ((default,#[]) : Page Sphere) = realPage (default,#[]) := by
    have h : (default : Sphere) = 0 := by ext <;> rfl
    simp only [realPage,point_zero,h,values,Array.map_empty]
  rw [he,Option.getD_map]

lemma Cache.real_node (C : Cache Point) (back : Bool) (j k : ℕ) :
    C.real.node back j k = (C.node back j k).real := rfl

variable {seed : Point} {supply : Point → Array Point}

/-- A sufficient condition on the table producer at any rational center. -/
def Supplies (P : Plan) (M : Masses) (e : ℝ) (supply : Point → Array Point) :=
  ∀ p, Precise P M e p.real (values (supply p))

lemma Supplies.size (hs : Supplies P M e supply) (p : Point) :
    (supply p).size = terms P := by
  rw [←(hs p).size,values,Array.size_map]

lemma Supplies.stored (hs : Supplies P M e supply) (seed : Point) (back : Bool)
    (hj : j ≤ P.steps) :
    let p := ((program P seed supply).build P.steps).page back j
    Precise P M e p.1.real (values p.2) := by
  dsimp only
  rw [Driver.series_eq _ _ hj]
  exact hs _

theorem Supplies.accurate (hs : Supplies P M e supply) (h₀ : ‖I - seed.real‖ ≤ noise P) :
    Accurate P M e I ((program P seed supply).build P.steps).real := by
  let a := program P seed supply
  have hp (back : Bool) (j : ℕ) (hj : j ≤ P.steps) :
      0 < ((a.build P.steps).page back j).2.size := by
    rw [Driver.series_eq _ _ hj]
    exact (terms_pos P).trans_eq (hs.size _).symm
  refine ⟨?_,?_,?_,?_⟩
  · intro back j hj
    rw [Cache.real_page]
    exact (hs.stored seed back hj).size
  · intro back
    rw [Cache.real_page,realPage,Driver.start_eq]
    exact h₀
  · intro back j hj
    rw [Cache.real_page,Cache.real_page,realPage,realPage,Driver.jump_eq _ _ hj]
    exact (hs.stored seed back hj.le).combine (turn_size back).le (update_ok P back (hp _ _ hj.le))
  intro back j hj k _ hu
  rw [Cache.real_page,Cache.real_node]
  apply (hs.stored seed back hj).combine hu
  change ‖_ - (evalRat ((a.build P.steps).page back j).2 (left P.nodes k)).real‖ ≤ _
  rw [evalRat_eq (hp _ _ hj),sub_self,norm_zero]
  exact div_nonneg (noise_pos _).le (by norm_num)

theorem Supplies.price (hs : Supplies P M e supply) (seed : Point) :
    let a := program P seed supply
    a.counted P.steps = (a.build P.steps,cost P) ∧
    ∀ back, a.single back P.steps = ((a.build P.steps).only back,(P.steps+1)*terms P) := by
  have h (back : Bool) (j : ℕ) (hj : j ≤ P.steps) :
      (((program P seed supply).build P.steps).page back j).2.size = terms P := by
    rw [Driver.series_eq _ _ hj]
    exact hs.size _
  exact ⟨Driver.counted_eq _ h,fun back => Driver.single_eq _ _ (h back)⟩

end Shared
end Horizon

end ThreeBody.Space

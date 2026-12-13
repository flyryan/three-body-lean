module

public import ThreeBody.SpaceSharedCut
public import ThreeBody.SpaceSharedCount

/-! # Four candidate brackets from a logarithmic number of comparisons -/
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

variable {α : Type} [Inhabited α] {C : Cache α} {q : ℕ → Bool} {r₀ : ℕ → ℕ → Bool}

/-- Calls the center comparator once per level. Then each of the two
retained centers contributes two final indices. Duplicates at the edge
are harmless and are counted here. -/
def narrow (P : Plan) (back : Bool) (q : ℕ → Bool) (r₀ : ℕ → ℕ → Bool) :
    List (Trial P) × ℕ :=
  let pages := pair q P.steps
  let panels := pages.1.map fun (j : Fin (P.steps+1)) =>
    let t := pair (r₀ j) P.nodes
    (t.1.map (fun k => (back,j,k)),t.2)
  (panels.flatMap Prod.fst,pages.2 + (panels.map Prod.snd).sum)

def comparisons (P : Plan) := depth P.steps + 2 * depth P.nodes

lemma narrow_count (P : Plan) (back : Bool) (q : ℕ → Bool) (r₀ : ℕ → ℕ → Bool) :
    (narrow P back q r₀).1.length = 4 ∧ (narrow P back q r₀).2 = comparisons P := by
  refine ⟨rfl,?_⟩
  simp [narrow,pair,cut_cost,comparisons,two_mul]

lemma narrow_hit {j : Fin (P.steps+1)} {k : Fin (P.nodes+1)}
    (hj : Separates q P.steps j) (hk : Separates (r₀ j) P.nodes k) (back : Bool) :
    (back,j,k) ∈ (narrow P back q r₀).1 := by
  apply List.mem_flatMap.mpr
  refine ⟨_,List.mem_map.mpr ⟨j,hj.hit,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨k,hk.hit,rfl⟩

lemma narrow_side {v : Trial P} (h : v ∈ (narrow P back q r₀).1) : v.1 = back := by
  obtain ⟨_,hm,hv⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  rfl

/-- The comparator is supplied independently of the scalar representation.
Only the active direction of the cache is ever consulted. -/
def select (P : Plan) (C : Cache α) (back : Bool) (cmp : Bool → α → Bool) :=
  narrow P back (fun j => cmp back (C.page back j).1)
    (fun j i => cmp false (C.node back j (i+1)))

abbrev Ticket (P : Plan) (α : Type) := Trial P × α × α

def Cache.ticket (C : Cache α) (v : Trial P) : Ticket P α :=
  (v,C.read (siteLeft v),C.read (siteRight v))

def shortlist (P : Plan) (C : Cache α) (back : Bool) (cmp : Bool → α → Bool) :
    List (Ticket P α) × ℕ :=
  let w := select P C back cmp
  (w.1.map C.ticket,w.2)

lemma shortlist_count (P : Plan) (C : Cache α) (back : Bool) (cmp : Bool → α → Bool) :
    (shortlist P C back cmp).1.length = 4 ∧
      (shortlist P C back cmp).2 = comparisons P := by
  simp only [shortlist,List.length_map,select]
  exact narrow_count _ _ _ _

/-- The unused branch can be erased. Both selectors reference the same
array, so the single-direction implementation contains just one chain. -/
def Cache.only (C : Cache α) (back : Bool) : Cache α :=
  let line := C.line back
  ⟨line,line,C.observe⟩

def Driver.single (a : Driver α) (back : Bool) (steps : ℕ) : Cache α × ℕ :=
  let w := a.billed back steps
  (⟨w.1,w.1,a.observe⟩,w.2)

lemma Driver.single_eq (a : Driver α) (back : Bool)
    (hp : ∀ j ≤ P.steps, ((a.build P.steps).page back j).2.size = terms P) :
    a.single back P.steps = ((a.build P.steps).only back,(P.steps+1)*terms P) := by
  rw [single,billed_eq a back hp,Cache.only,build_line]
  rfl

lemma Cache.only_page (C : Cache α) (back : Bool) (j : ℕ) :
    (C.only back).page back j = C.page back j := by
  cases back <;> rfl

lemma Cache.only_ticket (C : Cache α) {v : Trial P} (h : v.1 = back) :
    (C.only back).ticket v = C.ticket v := by
  subst back
  simp only [ticket,read,siteLeft,siteRight,node,only_page]
  rfl

lemma shortlist_only (P : Plan) (C : Cache α) (back : Bool) (cmp : Bool → α → Bool) :
    shortlist P (C.only back) back cmp = shortlist P C back cmp := by
  have h : select P (C.only back) back cmp = select P C back cmp := by
    simp only [select,Cache.node,Cache.only_page]
    rfl
  simp only [shortlist,h]
  congr 1
  exact List.map_congr_left fun _ hv => C.only_ticket (narrow_side hv)

end Shared
end Horizon

end ThreeBody.Space

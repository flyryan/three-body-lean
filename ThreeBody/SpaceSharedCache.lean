module

public import ThreeBody.SpatialTotalTerms

/-! # Two arrays of consecutive centers with a single coefficient table at each -/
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

/-- Each stored page has one center and the vector coefficients generated there. -/
abbrev Page (α : Type) := α × Array α

/-- The transition and the final probes consume the same array. The
construction is executable at arbitrary finite-precision vector types. -/
structure Driver (α : Type) where
  start : Bool → α
  series : Bool → ℕ → α → Array α
  jump : Bool → ℕ → Array α → α
  observe : Bool → ℕ → Array α → ℕ → α

structure Cache (α : Type) where
  forward : Array (Page α)
  reverse : Array (Page α)
  observe : Bool → ℕ → Array α → ℕ → α

variable {α : Type} [Inhabited α] {a : Driver α} {C : Cache α}

def entry (v : Array (Page α)) (j : ℕ) : Page α :=
  v[j]?.getD (default,#[])

def Driver.appendAt (a : Driver α) (back : Bool) (j : ℕ)
    (B : α) (v : Array (Page α)) : Array (Page α) :=
  v.push (B,a.series back j B)

def Driver.line (a : Driver α) (back : Bool) : ℕ → Array (Page α)
  | 0 => a.appendAt back 0 (a.start back) #[]
  | n+1 =>
    let v := a.line back n
    let B := a.jump back n (entry v n).2
    a.appendAt back (n+1) B v

def Driver.build (a : Driver α) (steps : ℕ) : Cache α :=
  ⟨a.line false steps,a.line true steps,a.observe⟩

def Cache.line (C : Cache α) (back : Bool) := if back then C.reverse else C.forward
def Cache.page (C : Cache α) (back : Bool) (j : ℕ) := entry (C.line back) j
def Cache.node (C : Cache α) (back : Bool) (j k : ℕ) :=
  C.observe back j (C.page back j).2 k

lemma Driver.line_size (a : Driver α) (back : Bool) (m : ℕ) :
    (a.line back m).size = m+1 := by
  induction m with
  | zero => simp [line,appendAt]
  | succ m ih => simp [line,appendAt,ih]

lemma Driver.build_line (a : Driver α) (back : Bool) (m : ℕ) :
    (a.build m).line back = a.line back m := by
  cases back <;> rfl

lemma Driver.keep (a : Driver α) (back : Bool) (hj : j ≤ m) :
    entry (a.line back (m+1)) j = entry (a.line back m) j := by
  have h : j < (a.line back m).size := by rw [line_size]; exact Nat.lt_succ_of_le hj
  simp only [line,appendAt,entry,Array.getElem?_push_lt h,Array.getElem?_eq_getElem h]

lemma Driver.prefix_entry (a : Driver α) (back : Bool) (hj : j ≤ m) :
    (a.build m).page back j = entry (a.line back j) j := by
  rw [Cache.page,build_line]
  induction m, hj using Nat.le_induction with
  | base => rfl
  | succ m h ih => exact (a.keep back h).trans ih

lemma Driver.tip (a : Driver α) (back : Bool) (m : ℕ) :
    entry (a.line back (m+1)) (m+1) =
      let B := a.jump back m (entry (a.line back m) m).2
      (B,a.series back (m+1) B) := by
  have h (x : Page α) : entry ((a.line back m).push x) (m+1) = x := by
    unfold entry
    have hs := a.line_size back m
    rw [← hs,Array.getElem?_push_size]
    rfl
  exact h _

lemma Driver.start_eq (a : Driver α) (back : Bool) (m : ℕ) :
    ((a.build m).page back 0).1 = a.start back := by
  rw [a.prefix_entry back (Nat.zero_le m)]
  rfl

lemma Driver.series_eq (a : Driver α) (back : Bool) (hj : j ≤ m) :
    ((a.build m).page back j).2 =
      a.series back j ((a.build m).page back j).1 := by
  rw [a.prefix_entry back hj]
  cases j with
  | zero => rfl
  | succ j => rw [tip]

lemma Driver.jump_eq (a : Driver α) (back : Bool) (hj : j < m) :
    ((a.build m).page back (j+1)).1 =
      a.jump back j ((a.build m).page back j).2 := by
  rw [a.prefix_entry back hj, a.prefix_entry back hj.le, tip]

end Shared
end Horizon

end ThreeBody.Space

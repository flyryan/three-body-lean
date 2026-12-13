module

public import ThreeBody.SpaceSharedBinary

/-! # Both time directions begin with the same page -/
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

abbrev Feed := Point → Array Point × ℕ

def Feed.rows (g : Feed) (p : Point) := (g p).1

structure Line where
  pages : Array (Page Point)
  vectors : ℕ
  runs : ℕ

/-- Start with a precomputed table. Charge here only for additional pages. -/
def extend (P : Plan) (g : Feed) (back : Bool) (first : Page Point) : ℕ → Line
  | 0 => ⟨#[first],0,0⟩
  | n+1 =>
    let l := extend P g back first n
    let q := update P back (entry l.pages n).2
    let w := g q
    ⟨l.pages.push (q,w.1),l.vectors+w.1.size,l.runs+w.2⟩

structure Store where
  cache : Cache Point
  vectors : ℕ
  runs : ℕ

def joint (P : Plan) (g : Feed) (p : Point) : Store :=
  let w := g p
  let first := (p,w.1)
  let f := extend P g false first P.steps
  let r := extend P g true first P.steps
  ⟨⟨f.pages,r.pages,fun _ _ t k => evalRat t (left P.nodes k)⟩,
    w.1.size+f.vectors+r.vectors,w.2+f.runs+r.runs⟩

variable {g : Feed}

lemma extend_eq (P : Plan) (g : Feed) (p : Point) (back : Bool) (m : ℕ) :
    (extend P g back (p,(g p).1) m).pages = (program P p g.rows).line back m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [extend,Driver.line]
    dsimp only
    rw [ih]
    rfl

theorem joint_cache (P : Plan) (g : Feed) (p : Point) :
    (joint P g p).cache = (program P p g.rows).build P.steps := by
  simp only [joint,extend_eq]
  rfl

lemma extend_counts (hs : Supplies P M e g.rows) (hr : ∀ q, 1 ≤ (g q).2)
    (back : Bool) (first : Page Point) (m : ℕ) :
    (extend P g back first m).vectors = m * terms P ∧
    m ≤ (extend P g back first m).runs := by
  induction m with
  | zero => simp only [extend,zero_mul,le_refl,and_self]
  | succ m ih =>
    let q := update P back (entry (extend P g back first m).pages m).2
    have hq : (g q).1.size = terms P := hs.size q
    have hk := hr q
    rw [extend]
    dsimp only
    exact ⟨by rw [ih.1,hq,Nat.succ_mul], Nat.add_le_add ih.2 hk⟩

def uniqueCost (P : Plan) := (2 * P.steps + 1) * terms P

theorem joint_counts (hs : Supplies P M e g.rows) (hr : ∀ q, 1 ≤ (g q).2) (p : Point) :
    (joint P g p).vectors = uniqueCost P ∧ 2 * P.steps + 1 ≤ (joint P g p).runs := by
  have hf := extend_counts hs hr false (p,(g p).1) P.steps
  have hb := extend_counts hs hr true (p,(g p).1) P.steps
  have hp := hr p
  have h : (g p).1.size = terms P := hs.size p
  simp only [joint,h,hf.1,hb.1,uniqueCost]
  exact ⟨by ring, by have := hf.2; have := hb.2; omega⟩

lemma uniqueCost_save (P : Plan) : uniqueCost P + terms P = cost P := by
  unfold uniqueCost cost
  ring

end Shared
end Horizon

end ThreeBody.Space

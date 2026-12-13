module

public import ThreeBody.SpaceSharedCache

/-! # Counting coefficient generation along both chains, before any node evaluations -/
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

variable {α : Type} [Inhabited α] {a : Driver α} {C : Cache α}

def terms (P : Plan) := tightTerms P.bits (P.steps+1)
def cost (P : Plan) := 2 * (P.steps+1) * terms P

lemma terms_pos (P : Plan) : 0 < terms P := by
  unfold terms tightTerms
  omega

lemma previous_bound (P : Plan) : P.cost = P.trials * cost P := by
  unfold Plan.cost cost terms
  ring

/-- Increment the charge exactly when the new coefficient vector array is produced. -/
def Driver.record (a : Driver α) (back : Bool) (j : ℕ) (B : α)
    (w : Array (Page α) × ℕ) : Array (Page α) × ℕ :=
  let values := a.series back j B
  (w.1.push (B,values),w.2+values.size)

def Driver.billed (a : Driver α) (back : Bool) : ℕ → Array (Page α) × ℕ
  | 0 => a.record back 0 (a.start back) (#[],0)
  | n+1 =>
    let w := a.billed back n
    a.record back (n+1) (a.jump back n (entry w.1 n).2) w

def Driver.counted (a : Driver α) (steps : ℕ) : Cache α × ℕ :=
  let f := a.billed false steps
  let p := a.billed true steps
  (⟨f.1,p.1,a.observe⟩,f.2+p.2)

lemma Driver.billed_eq (a : Driver α) (back : Bool) (hm :
    ∀ j ≤ m, ((a.build m).page back j).2.size = N) :
    a.billed back m = (a.line back m,(m+1)*N) := by
  induction m with
  | zero =>
    have h := hm 0 le_rfl
    rw [series_eq _ _ le_rfl,start_eq] at h
    simp only [billed,record,line,appendAt,h,zero_add,one_mul]
  | succ m ih =>
    have h := hm (m+1) le_rfl
    rw [prefix_entry _ _ le_rfl,tip] at h
    dsimp only at h
    have hm' : ∀ j ≤ m, ((a.build m).page back j).2.size = N := by
      intro j hj
      have h' := hm j (Nat.le_succ_of_le hj)
      rwa [prefix_entry _ _ (Nat.le_succ_of_le hj),← a.prefix_entry back hj] at h'
    rw [billed,ih hm',line,record,appendAt]
    dsimp only
    rw [h,Nat.succ_mul (m+1)]

/-- The number actually charged is independent of the mesh resolution. -/
theorem Driver.counted_eq (a : Driver α)
    (hp : ∀ back, ∀ j ≤ P.steps, ((a.build P.steps).page back j).2.size = terms P) :
    a.counted P.steps = (a.build P.steps,cost P) := by
  rw [counted,billed_eq a false (hp false),billed_eq a true (hp true)]
  dsimp only [build,cost]
  rw [two_mul,add_mul (P.steps+1) (P.steps+1)]

/-- A right endpoint is another left endpoint three nodes away. -/
lemma right_eq_left (n k : ℕ) : right n k = left n (k+3) := by
  unfold left right
  push_cast
  ring

/-- Indices include the extra three positions used by the last three trials. -/
abbrev Site (P : Plan) := Bool × Fin (P.steps+1) × Fin (P.nodes+4)

def siteLeft (v : Trial P) : Site P :=
  (v.1,v.2.1,⟨v.2.2.val,by have := v.2.2.isLt; omega⟩)

def siteRight (v : Trial P) : Site P :=
  (v.1,v.2.1,⟨v.2.2.val+3,by have := v.2.2.isLt; omega⟩)

def Cache.read (C : Cache α) (v : Site P) := C.node v.1 v.2.1 v.2.2

lemma site_count (P : Plan) : Fintype.card (Site P) = 2*(P.steps+1)*(P.nodes+4) := by
  simp [Site,mul_assoc]

end Shared
end Horizon

end ThreeBody.Space

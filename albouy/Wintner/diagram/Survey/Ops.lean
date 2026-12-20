module

public import Survey.Signs

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

/-- The only operations needed for the centrality test. -/
structure Ops (α : Type) where
  lit : ℚ → α
  sub : α → α → α
  add : α → α → α
  scale : ℚ → α → α
  mul : α → α → α
  sign : α → Ordering

structure Models (A : Ops α) (f : α → ℝ) : Prop where
  lit : ∀ q, f (A.lit q) = (q : ℝ)
  sub : ∀ x y, f (A.sub x y) = f x-f y
  add : ∀ x y, f (A.add x y) = f x+f y
  scale : ∀ q x, f (A.scale q x) = (q : ℝ)*f x
  mul : ∀ x y, f (A.mul x y) = f x*f y
  sign : ∀ x, Reads (A.sign x) (f x)

def rationals : Ops ℚ where
  lit := id
  sub := (· - ·)
  add := (· + ·)
  scale := (· * ·)
  mul := (· * ·)
  sign := fun q => if q<0 then .lt else if q=0 then .eq else .gt

theorem base_ok : Models rationals (fun x=>(x : ℝ)) := by
  constructor
  · exact fun _=>rfl
  · exact Rat.cast_sub
  · exact Rat.cast_add
  · exact Rat.cast_mul
  · exact Rat.cast_mul
  intro q
  change Reads (if q<0 then .lt else if q=0 then .eq else .gt) (q:ℝ)
  split
  · change (q:ℝ)<0;norm_cast
  split
  · change (q:ℝ)=0;norm_cast
  change (0:ℝ)<q
  exact_mod_cast show 0<q by grind

def Ops.isZero (A : Ops α) (x : α) := A.sign x == Ordering.eq

lemma Models.isZero {A : Ops α} {f : α → ℝ} (p : Models A f) (x : α) :
    A.isZero x=true ↔ f x=0 := by
  have h:=p.sign x
  unfold Ops.isZero
  cases c : A.sign x <;> rw [c] at h <;> simp [Reads] at h ⊢
  · exact h.ne
  · exact h
  exact h.ne'

end Survey

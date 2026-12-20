module

public import Survey.Adjoin

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

abbrev Pair := Label × Label
def both (p : Pair) (i j : Label) := (i=p.1 ∧ j=p.2) ∨ (i=p.2 ∧ j=p.1)

instance (p : Pair) (i j : Label) : Decidable (both p i j) := by
  unfold both
  infer_instance

def attach (B : Ops α) (T : Table α) (p : Pair) : Table (α × α) := fun i j =>
  if both p i j then (B.lit 0,B.lit 1) else (T i j,B.lit 0)

def pairs : List Pair := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem cover : ∀ i j : Label, i=j ∨ ∃ p∈pairs,both p i j := by
  decide +kernel

/-- The consumer works with arbitrary exact arithmetic. Its table receives the
six positive or zero square roots, symmetrically and with diagonal zero. -/
abbrev Consumer := ∀ {β : Type}, Ops β → Table β → Bool

def roots (x : Input) (finish : Consumer) :
    List Pair → {β : Type} → Ops β → Table β → Bool
  | [],_,B,T => finish B T
  | p::ps,_,B,T => roots x finish ps (extend B (x.data p.1 p.2)) (attach B T p)

def inspect (x : Input) (finish : Consumer) : Bool :=
  roots x finish pairs rationals (fun _ _=>0)

def Ready (u : Row Label ℝ) (ps : List Pair) (f : α → ℝ) (T : Table α) :=
  ∀ i j, (∀ p∈ps,¬both p i j) → f (T i j)=len (u i-u j)

lemma root_size (w : edge u=A.squares) (i j : Label) :
    √(A.data i j:ℝ)=len (u i-u j) := by
  change √(A.squares i j)=_
  rw [←w,len,root_real]
  rfl

lemma root_pos (w : edge u=A.squares) (i j : Label) : 0≤A.data i j := by
  have a : 0≤A.squares i j := by rw [←w];exact dot_nonneg _
  change 0≤(A.data i j:ℝ) at a
  exact_mod_cast a

variable {B : Ops α} {f : α → ℝ} {T : Table α} {p : Pair} {ps : List Pair}

lemma Ready.step (a : Ready u (p::ps) f T) (h : Models B f) (w : edge u=A.squares) :
    Ready u ps (read f (A.data p.1 p.2)) (attach B T p) := by
  intro i j s
  unfold attach
  split
  · simp only [read,h.lit,Rat.cast_zero,Rat.cast_one,mul_one,zero_add,root_size w]
    rename_i d
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact len_sub _ _
  rename_i d
  simp only [read,h.lit,Rat.cast_zero,mul_zero,add_zero]
  exact a _ _ (by simpa only [List.forall_mem_cons] using And.intro d s)


variable {finish : Consumer} {target : Prop}

theorem run_ok (w : edge u=A.squares)
    (last : ∀ {β : Type} (C : Ops β) (g : β → ℝ) (S : Table β), Models C g →
      (∀ i j,g (S i j)=len (u i-u j)) → (finish C S=true ↔ target))
    (h : Models B f) (a : Ready u ps f T) :
    roots A finish ps B T=true ↔ target := by
  induction ps generalizing α with
  | nil =>
    rw [roots]
    exact last B f T h (fun i j=>a i j (by simp))
  | cons p ps ih =>
    rw [roots]
    exact ih (h.extend (root_pos w _ _)) (a.step h w)

theorem inspect_ok (w : edge u=A.squares)
    (last : ∀ {β : Type} (C : Ops β) (g : β → ℝ) (S : Table β), Models C g →
      (∀ i j,g (S i j)=len (u i-u j)) → (finish C S=true ↔ target)) :
    inspect A finish=true ↔ target := by
  refine run_ok w last base_ok ?_
  intro i j t
  rcases cover i j with rfl|⟨p,b,d⟩
  · simp [len,root_real]
  exact (t p b d).elim

end Survey

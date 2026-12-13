module

public import ThreeBody.SpaceSharedReload

/-! # Precision refinement at a rounded center without recomputing the accepted table -/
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

/-- A trial at one working precision. The vector table is generated once. -/
@[noinline] def attempt (P : Plan) (c : Circuit.Plan) (d₀ : Input) (j : ℕ) :
    Option (Array Point) :=
  let m := terms P
  let n := Enclosures.scale (m+3) j
  let t := generate c d₀ (m-1) n
  if precise t m n (m+3) then some (takeTable t m n) else none

def CanRead (P : Plan) (c : Circuit.Plan) (d₀ : Input) : Prop :=
  ∃ j, (attempt P c d₀ j).isSome = true

theorem canRead (P : Plan) (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I) :
    CanRead P c d₀ := by
  obtain ⟨j,hj⟩ := hd.available c (terms P) (terms P+3)
  refine ⟨j,?_⟩
  simp only [attempt,hj,ite_true,Option.isSome_some]

theorem attempt_precise (hd : Describes d₀ M e (width M e) I) (p : Point)
    (h : attempt P c (reload d₀ p) j = some w) : Precise P M e p.real (values w) := by
  simp only [attempt] at h
  split at h
  · next ht =>
      cases h
      exact read_table hd p _ ht
  contradiction

/-- In the compiled program the least successful index occurs only in
proofs. The returned count includes the successful pass. -/
def seekValue {α : Type} (test : ℕ → Option α) (h : ∃ j, (test j).isSome = true) (j : ℕ)
    (hj : j ≤ Nat.find h) :
    {r : α × ℕ // test (Nat.find h) = some r.1 ∧ r.2 = Nat.find h + 1} :=
  match he : test j with
  | some w => ⟨(w,j+1),by
    have h' := Nat.find_min' h (m := j) (by simp [he])
    rw [le_antisymm h' hj,he]
    exact ⟨rfl,rfl⟩⟩
  | none => seekValue test h (j+1) (by
    have h' := Nat.find_spec h
    have hn : j ≠ Nat.find h := by
      intro hn
      rw [←hn,he] at h'
      contradiction
    omega)
termination_by Nat.find h - j
decreasing_by
  have h' := Nat.find_spec h
  have hn : j ≠ Nat.find h := by
    intro hn
    rw [←hn,he] at h'
    contradiction
  omega

def allPages (P : Plan) (c : Circuit.Plan) (d₀ : Input)
    (h : ∀ p, CanRead P c (reload d₀ p)) (p : Point) : Array Point × ℕ :=
  (seekValue (attempt P c (reload d₀ p)) (h p) 0 (Nat.zero_le _)).val

theorem allPages_ok (P : Plan) (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I)
    (h : ∀ p, CanRead P c (reload d₀ p)) :
    Supplies P M e (fun p => (allPages P c d₀ h p).1) :=
  fun p => attempt_precise hd p (seekValue (attempt P c (reload d₀ p)) (h p) 0 (Nat.zero_le _)).property.1

theorem allPages_count (P : Plan) (c : Circuit.Plan) (d₀ : Input)
    (h : ∀ p, CanRead P c (reload d₀ p)) (p : Point) :
    (allPages P c d₀ h p).2 = Nat.find (h p) + 1 :=
  (seekValue (attempt P c (reload d₀ p)) (h p) 0 (Nat.zero_le _)).property.2

end Shared
end Horizon

end ThreeBody.Space

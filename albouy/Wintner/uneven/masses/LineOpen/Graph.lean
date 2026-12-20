module

public import RealPatch.Uniform
public import LinePack.Physical

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

variable {f g : α → ℝ} {a b : ℝ}

lemma nonzero (h : W.sends f a) (p : a≠0) : ∀ᶠ j in W.along.toFilter, f j≠0 :=
  Ultrafilter.eventually_not.mpr (fun y=>p ((h.eq W.zero).mpr y))

lemma nz (h : W.sends f a) (p : ∀ᶠ j in W.along.toFilter, f j≠0) : a≠0 :=
  fun k=>Ultrafilter.eventually_not.mp p ((h.eq W.zero).mp k)

lemma num (W : Window α) (n : ℕ) [n.AtLeastTwo] : W.sends (fun _=>(OfNat.ofNat n : ℝ)) (OfNat.ofNat n : ℝ) := by
  exact W.nat n

/-- The evaluation on a finite list respects the addition and multiplication
needed by the coefficient recurrence, even at arbitrarily large indices. -/
def bridge (W : Window α) : LineSeries.Link (α→ℝ) ℝ where
  ok := W.sends
  zero := W.zero
  plus := fun h k=>h.add k
  minus := fun h k=>h.sub k
  times := fun h k=>h.mul k

def Vals (W : Window α) (X : α→Vec ℝ) (Y : Vec ℝ) :=
  ∀ i, W.sends (fun j=>X j i) (Y i)

namespace Vals
variable {X Y Z : α→Vec ℝ} {x y z : Vec ℝ}
lemma add (r : Vals W X x) (s : Vals W Y y) : Vals W (fun j=>X j+Y j) (x+y) :=
  fun i=>(r i).add (s i)

lemma smul (r : W.sends f a) (s : Vals W X x) : Vals W (fun j=>f j • X j) (a • x) :=
  fun i=>r.mul (s i)

lemma shape (r : W.sends f a) (s : W.sends g b) :
    Vals W (fun j=>EqualStep.shape (f j) (g j)) (EqualStep.shape a b) := by
  intro i
  fin_cases i
  · exact W.zero
  · exact W.zero
  · exact r
  · exact s

lemma site (r : W.sends f a) (s : W.sends g b) :
    Vals W (fun j=>sites (f j) (g j)) (sites a b) := by
  intro i
  fin_cases i
  · exact W.zero
  · exact num W 2
  · exact r
  · exact s

lemma det (r : Vals W X x) (s : Vals W Y y) (t : Vals W Z z) :
    W.sends (fun j=>bracket (X j) (Y j) (Z j)) (bracket x y z) := by
  let lift (U : α→Vec ℝ) : Vec (α→ℝ) := fun i j=>U j i
  have h := (bridge W).det (A:=lift X) (A':=x) (B:=lift Y) (B':=y)
    (C:=lift Z) (C':=z) r s t
  simp only [LineSeries.triple_eq,bracket_eq] at h ⊢
  exact h
end Vals

end LineOpen

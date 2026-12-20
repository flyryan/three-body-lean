module

public import Beam.Motion
public import Chords.Answer
public import Mathlib.RingTheory.PowerSeries.Derivative

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}

/-- An edge quantity off the diagonal, polynomial in secant slope to degree k,
    recording the coefficient of degree k (possibly zero). -/
def Tag (X Y : ι→ℝ) (F : ι→ι→ℝ) (k : ℕ) (r : ℝ) :=
  ∃ p : Polynomial ℝ,p.natDegree ≤ k ∧ p.coeff k = r ∧
    ∀ i j,i ≠ j → F i j = p.eval (rel X Y i j)

lemma Tag.constant (X Y : ι→ℝ) (r : ℝ) : Tag X Y (fun _ _ => r) 0 r := by
  refine ⟨C r,by simp,by simp,?_⟩
  simp

lemma Tag.variable (X Y : ι→ℝ) : Tag X Y (rel X Y) 1 1 := by
  refine ⟨Polynomial.X,by simp,by simp,?_⟩
  simp

lemma Tag.zero (X Y : ι→ℝ) (k : ℕ) : Tag X Y (fun _ _ => 0) k 0 := by
  refine ⟨0,by simp,by simp,?_⟩
  simp

lemma Tag.congr (h : Tag X Y F k r) (e : ∀ i j,i≠j → H i j=F i j) :
    Tag X Y H k r := by
  obtain ⟨p,d,c,u⟩ := h
  exact ⟨p,d,c,fun i j hij => (e i j hij).trans (u i j hij)⟩

lemma Tag.add (h : Tag X Y F k r) (g : Tag X Y H k s) :
    Tag X Y (fun i j => F i j+H i j) k (r+s) := by
  obtain ⟨p,d,c,u⟩ := h
  obtain ⟨q,b,a,v⟩ := g
  refine ⟨p+q,natDegree_add_le_of_degree_le d b,by rw [coeff_add,c,a],?_⟩
  intro i j hij
  simp only [eval_add,u i j hij,v i j hij]

lemma Tag.mul (h : Tag X Y F k r) (g : Tag X Y H ℓ s) :
    Tag X Y (fun i j => F i j*H i j) (k+ℓ) (r*s) := by
  obtain ⟨p,d,c,u⟩ := h
  obtain ⟨q,b,a,v⟩ := g
  refine ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add d b),?_,?_⟩
  · rw [coeff_mul_add_eq_of_natDegree_le d b,c,a]
  intro i j hij
  simp only [eval_mul,u i j hij,v i j hij]

lemma Tag.scale (h : Tag X Y F k r) (s : ℝ) :
    Tag X Y (fun i j => s*F i j) k (s*r) := by
  simpa only [zero_add] using (Tag.constant X Y s).mul h

lemma Tag.raise (h : Tag X Y F k r) (e : k<ℓ) : Tag X Y F ℓ 0 := by
  obtain ⟨p,d,c,u⟩ := h
  exact ⟨p,d.trans e.le,coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt d e),u⟩

lemma Tag.sum {κ : Type} {S : Finset κ} {f : κ→ι→ι→ℝ} {g : κ→ℝ}
    (e : ∀ l∈S,Tag X Y (f l) k (g l)) :
    Tag X Y (fun i j => ∑ l∈S,f l i j) k (∑ l∈S,g l) := by
  induction S using Finset.induction_on with
  | empty => simpa only [sum_empty] using Tag.zero X Y k
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (e a (mem_insert_self _ _)).add (ih fun l hl => e l (mem_insert_of_mem hl))

end Strait

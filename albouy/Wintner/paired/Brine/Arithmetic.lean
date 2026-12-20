module

public import Brine.Track

@[expose] public section
noncomputable section
namespace Brine
open Set Filter Topology Polynomial Horizon Finset
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {n k l m : ℕ} {a b c : ℝ} {f g h : ℝ → ℝ} {p q : Deck}
variable {A B C₀ : ps}
lemma Bound.plus (l : Bound p n) (r : Bound q n) : Bound (fun i=>p i+q i) n := by
  intro i hi
  dsimp only
  have := natDegree_add_le (p i) (q i)
  have := l i hi
  have := r i hi
  omega

lemma Bound.minus (l : Bound p n) (r : Bound q n) : Bound (fun i=>p i-q i) n := by
  intro i hi
  dsimp only
  have := natDegree_sub_le (p i) (q i)
  have := l i hi
  have := r i hi
  omega

lemma Bound.product (l : Bound p n) (r : Bound q n) : Bound (convolution p q) n := by
  intro i hi
  have j : (convolution p q i).natDegree ≤ i/3 := by
    refine natDegree_sum_le_of_forall_le _ _ fun u hu=>?_
    have z := mem_antidiagonal.mp hu
    have w:=l u.1 (by omega)
    have h:=r u.2 (by omega)
    exact natDegree_mul_le.trans (by omega)
  omega

lemma Track.add (a : Track n f) (b : Track n g) : Track n (fun t => f t + g t) := by
  obtain ⟨_,h,v⟩ := a
  obtain ⟨_,l,w⟩ := b
  exact ⟨_,h.plus l,v.plus w⟩

lemma Track.sub (a : Track n f) (b : Track n g) : Track n (fun t => f t - g t) := by
  obtain ⟨_,h,v⟩ := a
  obtain ⟨_,l,w⟩ := b
  exact ⟨_,h.minus l,v.minus w⟩

lemma Track.mul (a : Track n f) (b : Track n g) : Track n (fun t => f t * g t) := by
  obtain ⟨_,h,v⟩ := a
  obtain ⟨_,l,w⟩ := b
  exact ⟨_,h.mul l,v.product w⟩

lemma Track.pow (a : Track n f) (m : ℕ) : Track n (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using track_const n 1
  | succ m h => simpa only [pow_succ] using h.mul a

lemma track_sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ}
    (h : ∀ i∈s, Track n (u i)) : Track n (fun t => ∑ i∈s, u i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using track_const n 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self _ _)).add (ih (fun j u => h j (Finset.mem_insert_of_mem u)))

end Brine

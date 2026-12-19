module

public import Horizon.Nearby
public import Mathlib.Algebra.DualNumber

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

def dual (a d : ps) : dp := (a,d)
@[simp] lemma primal (a d : ps) : (dual a d).fst=a := rfl
@[simp] lemma tangent_part (a d : ps) : (dual a d).snd=d := rfl

/-- A common leading series and the leading series of the first difference.
All assertions concern actual values, including the multiplication by time. -/
structure Twin (f g : ℝ → ℝ) (a : dp) : Prop where
  left : Head f a.fst
  right : Head g a.fst
  variation : Head (fun t => t*(f t-g t)) a.snd

namespace Twin
variable {f g u v : ℝ → ℝ} {a b : dp} {r : ps}

lemma same (l : Head f r) : Twin f f (dual r 0) := by
  refine ⟨l,l,?_⟩
  simpa only [sub_self,mul_zero,map_zero,tangent_part] using (head_const 0)

lemma sub (x : Twin f g a) (y : Twin u v b) :
    Twin (fun t => f t-u t) (fun t => g t-v t) (a-b) := by
  refine ⟨x.left.sub y.left,x.right.sub y.right,(x.variation.sub y.variation).congr ?_⟩
  filter_upwards with t
  ring

lemma add (x : Twin f g a) (y : Twin u v b) :
    Twin (fun t => f t+u t) (fun t => g t+v t) (a+b) := by
  refine ⟨x.left.add y.left,x.right.add y.right,(x.variation.add y.variation).congr ?_⟩
  filter_upwards with t
  ring

lemma mul (x : Twin f g a) (y : Twin u v b) :
    Twin (fun t => f t*u t) (fun t => g t*v t) (a*b) := by
  refine ⟨x.left.mul y.left,x.right.mul y.right,?_⟩
  rw [DualNumber.snd_mul]
  apply ((x.left.mul y.variation).add (x.variation.mul y.right)).congr
  filter_upwards with t
  ring

lemma zero (x : Twin f g a) (l : ∀ᶠ t in atTop,f t=0) (r : ∀ᶠ t in atTop,g t=0) : a=0 := by
  refine TrivSqZeroExt.ext (x.left.zero l) (x.variation.zero ?_)
  filter_upwards [l,r] with t h k
  rw [h,k,sub_zero,mul_zero]

lemma nat (n : ℕ) : Twin (fun _ => (n:ℝ)) (fun _ => (n:ℝ)) (n:dp) := by
  have t : dual (n:ps) 0=(n:dp) := by
    apply TrivSqZeroExt.ext <;> simp [dual]
  rw [←t];exact same (head_nat n)

lemma sum {ι : Type} (l : Finset ι) {f g : ℝ→ι→ℝ} {s : ι→dp}
    (x : ∀ i∈l,Twin (fun t => f t i) (fun t => g t i) (s i)) :
    Twin (fun t => ∑ i∈l,f t i) (fun t => ∑ i∈l,g t i) (∑ i∈l,s i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using nat 0
  | @insert i l k ih =>
    simp only [Finset.sum_insert k]
    exact (x i (Finset.mem_insert_self _ _)).add (ih fun j v => x j (Finset.mem_insert_of_mem v))
end Twin

end Horizon

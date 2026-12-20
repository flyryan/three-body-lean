import ScaleRayLine

/-! Two-parameter specialisation with a separate radial direction for each block. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {ι : Type}
abbrev Term (ι : Type) := ℝ → ℝ → (ι → ℝ) → ℝ


/-- Coefficients depend in a regular way on two positive scales. -/
def Coeff (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ y : ℝ, 0 < y → Regular (fun x => f x y)) ∧
  (∀ x : ℝ, 0 < x → Regular (f x))

namespace Coeff
variable {f g : ℝ → ℝ → ℝ}

theorem left {u : ℝ → ℝ} (h : Regular u) : Coeff (fun x _ => u x) :=
  ⟨fun _ _ => h,fun _ _ => .const _⟩

theorem right {u : ℝ → ℝ} (h : Regular u) : Coeff (fun _ => u) :=
  ⟨fun _ _ => .const _,fun _ _ => h⟩

theorem const (a : ℝ) : Coeff (fun _ _ => a) := left (.const a)

theorem add (h : Coeff f) (k : Coeff g) : Coeff (fun x y => f x y + g x y) :=
  ⟨fun y a => (h.1 y a).add (k.1 y a), fun x a => (h.2 x a).add (k.2 x a)⟩

theorem mul (h : Coeff f) (k : Coeff g) : Coeff (fun x y => f x y * g x y) :=
  ⟨fun y a => (h.1 y a).mul (k.1 y a), fun x a => (h.2 x a).mul (k.2 x a)⟩

theorem sub (h : Coeff f) (k : Coeff g) : Coeff (fun x y => f x y - g x y) :=
  ⟨fun y a => (h.1 y a).sub (k.1 y a), fun x a => (h.2 x a).sub (k.2 x a)⟩

theorem unique (h : Coeff f) (v : ∀ᶠ y in atTop, ∀ᶠ x in atTop, f x y = 0)
    {x y : ℝ} (a : 0 < x) (b : 0 < y) : f x y = 0 := by
  apply (h.2 x a).unique _ b
  filter_upwards [v,eventually_gt_atTop (0:ℝ)] with z k l
  exact (h.1 z l).unique k a

end Coeff

/-- A polynomial expression in the radial velocity parameters, with two scales. -/
inductive Formula : Term ι → Prop
  | base {u} : Coeff u → Formula (fun x y _ => u x y)
  | slot (i : ι) : Formula (fun _ _ z => z i)
  | add {f g : Term ι} : Formula f → Formula g →
      Formula (fun x y z => f x y z + g x y z)
  | mul {f g : Term ι} : Formula f → Formula g →
      Formula (fun x y z => f x y z * g x y z)

namespace Formula
variable {f g : Term ι}

theorem const (a : ℝ) : Formula (fun _ _ (_ : ι → ℝ) => a) :=
  .base (.const a)

theorem sub (h : Formula f) (k : Formula g) : Formula (fun x y z => f x y z - g x y z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem fixed (h : Formula f) (z : ι → ℝ) : Coeff (fun x y => f x y z) := by
  induction h with
  | base u => exact u
  | slot i => exact .const _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

theorem sum {κ : Type*} {s : Finset κ} {u : κ → Term ι}
    (h : ∀ i ∈ s, Formula (u i)) : Formula (fun x y z => ∑ i ∈ s, u i x y z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (ι:=ι) 0
  | @insert a s n ih =>
    simp only [Finset.sum_insert n]
    exact (h a (by simp)).add (ih (fun i k => h i (Finset.mem_insert_of_mem k)))

end Formula

end
end Three.ScaleRay

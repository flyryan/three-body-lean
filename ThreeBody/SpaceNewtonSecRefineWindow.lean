module

public import ThreeBody.SpaceNewtonSecRefineLoop
public import ThreeBody.SpaceNewtonScanProof

/-! # Finite rational measurement windows for a recalibration call. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

open Recover

namespace Refine
variable {N b₀' : ℕ} {f₀ f' : Index → ℚ} {a₀ a₁ : Index → ℝ}
  {i₁ i₂ : Index} {p₁ q₁ : ℚ} {η₀ δ₀ : ℝ}
  {τ₀ d₀ : Fin 7 → ℝ} {s₀ : Finset Index}

def validWindow (n : ℕ) (r : Report) : Prop :=
  r.right - r.left ≤ 2/2^n ∧ r.upper - r.lower ≤ 2/2^n
instance (n : ℕ) (r : Report) : Decidable (validWindow n r) := by
  unfold validWindow; infer_instance

def ready (n : ℕ) (ms : List Report) : Bool :=
  ms.length == 7 && ms.all (fun r => decide (validWindow n r))

def value (ms : List Report) (i : Index) : ℚ :=
  let r := ms[(row i).val]?.getD default
  if i.val%2 = 0 then (r.left+r.right)/2 else (r.lower+r.upper)/2

lemma middle_ok {u v : ℚ} (h : v-u ≤ 2/2^N) (ht : t ∈ Ioo (u:ℝ) (v:ℝ)) :
    |(((u+v)/2:ℚ):ℝ)-t| ≤ bit N := by
  have hh := (Rat.cast_le (K:=ℝ)).mpr h
  unfold bit
  push_cast at hh ⊢
  rw [div_eq_mul_inv] at hh
  rw [abs_le,div_eq_mul_inv 1]
  constructor <;> linarith only [hh,ht.1,ht.2]

lemma observed_ok {ms : List Report} (r : ready N ms = true)
    (i : Index) (h : (row i).val < ms.length)
    (ht : (ms.get ⟨(row i).val,h⟩).Contains F t) :
    |(value ms i:ℝ)-output i (ms.get ⟨(row i).val,h⟩).label F t| ≤ bit N := by
  have hh := of_decide_eq_true ((List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).2)
    _ (ms.get_mem ⟨(row i).val,h⟩))
  simp only [value,List.getElem?_eq_getElem h,Option.getD_some,output]
  split
  · exact middle_ok hh.1 ht.1
  exact middle_ok hh.2 ht.2

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space

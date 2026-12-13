module

public import ThreeBody.EscapeGrowth
public import ThreeBody.EscapeGlobal

/-! # The scalar reference as a smooth five-dimensional autonomous system -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {a b Y Q h : ℝ → ℝ} {T t u : ℝ}

namespace Scalar

abbrev State := ℝ × ℝ × ℝ × ℝ × ℝ

def start : State := (1,0,0,77/20,-1)
def d (x : State) := sep x.1 x.2.2.1
def regular := {x : State | 0 < d x}

def field (x : State) : State :=
  (x.2.1,
   x.2.2.2.2*x.1 - x.1^5/(2*d x^3),
   x.1^2*x.2.2.2.1,
   -3*x.1^2*x.2.2.1/d x^3,
   -x.1^3*x.2.1/d x^3)

lemma d_cont : Continuous d := by unfold d sep; fun_prop

lemma regular_open : IsOpen regular := isOpen_lt continuous_const d_cont

lemma start_ok : start ∈ regular := by
  change 0 < sep 1 0
  rw [sep_start]
  norm_num

lemma smooth (x : State) (hx : x ∈ regular) : ContDiffAt ℝ 1 field x := by
  have hp : 0 < d x := hx
  have hh : x.2.2.1^2+x.1^4/4 ≠ 0 := by
    rw [← sep_sq]
    exact (sq_pos_of_pos hp).ne'
  have hd : ContDiffAt ℝ 1 d x :=
    ContDiffAt.sqrt (f := fun x : State => x.2.2.1^2+x.1^4/4) (by fun_prop) hh
  unfold field
  fun_prop (disch := positivity)

lemma split_deriv {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → U × V} {v : U × V}
    (hd : HasDerivAt f v t) :
    HasDerivAt (fun r => (f r).1) v.1 t ∧ HasDerivAt (fun r => (f r).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ U V).hasFDerivAt.comp_hasDerivAt _ hd,
   (ContinuousLinearMap.snd ℝ U V).hasFDerivAt.comp_hasDerivAt _ hd⟩

lemma from_flow {z : ℝ → State} (hz : z 0 = start) (H : FlowPiece field (· ∈ regular) T z) :
    Reference (fun t => (z t).1) (fun t => (z t).2.1) (fun t => (z t).2.2.1)
      (fun t => (z t).2.2.2.1) (fun t => (z t).2.2.2.2) T := by
  have h₁ (r : ℝ) (hr : r ∈ Icc 0 T) := split_deriv (H _ hr).2
  have h₂ (r : ℝ) (hr : r ∈ Icc 0 T) := split_deriv (h₁ _ hr).2
  have h₃ (r : ℝ) (hr : r ∈ Icc 0 T) := split_deriv (h₂ _ hr).2
  have h₄ (r : ℝ) (hr : r ∈ Icc 0 T) := split_deriv (h₃ _ hr).2
  refine ⟨?_,?_,?_,?_,?_,fun r hr => (H _ hr).1,
    fun r hr => (h₁ _ hr).1,fun r hr => (h₂ _ hr).1,fun r hr => (h₃ _ hr).1,
    fun r hr => (h₄ _ hr).1,fun r hr => (h₄ _ hr).2⟩ <;> rw [hz] <;> rfl

end Scalar

end ThreeBody.Release.Escape

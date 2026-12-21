module

public import LineBasis.Supply

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineJet.Expr LineSpan

namespace Axes
variable {A : Axes}

variable {a p w : ℝ}
lemma known (g : A.Fit) (i : Slot) :
    Known (A.values a p w) (A.see i) (fun n=>table n i) := by
  intro n h
  apply supplied g i
  simp [acceptsAll,h]

lemma ready (g : A.Fit) : Ready (A.values a p w) studyHalf (A.data a p w 1 4) := by
  refine ⟨⟨A.key5 a p w,A.key7 a p w,?_,?_,A.key11 a p w,A.key13 a p w,known g⟩,supplied g⟩
  · intro r d
    change val _ 1=(1:ℝ)
    rw [eval_nat,Nat.cast_one]
  intro r d
  change val _ 4=(4:ℝ)
  rw [eval_nat]
  norm_num

lemma applies (g : A.Fit) {J P} (v : A.Record a p w 1 4 J P) (e : a≠0) :
    Accepts A.code a p w := ⟨e,_,_,ready g,v.law⟩

end Axes

end LineBasis

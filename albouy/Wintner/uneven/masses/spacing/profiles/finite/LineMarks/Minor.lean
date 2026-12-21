module

public import LineMarks.Vertical

@[expose] public section
namespace LineMarks
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineDigits Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

def Outer (p : Params K) := ¬(p.b=0 ∧ p.p=0 ∧ p.e=0)

lemma mult2 : multiplier K 2 2 = -1/32 := by
  norm_num [multiplier,jump,accel,bin,Nat.choose]
lemma mult3 : multiplier K 3 2 = 5/128 := by
  norm_num [multiplier,jump,accel,bin,Nat.choose]
lemma mult4 : multiplier K 4 2 = -21/512 := by
  norm_num [multiplier,jump,accel,bin,Nat.choose]
lemma mult5 : multiplier K 5 2 = 21/512 := by
  norm_num [multiplier,jump,accel,bin,Nat.choose]

lemma vertical_minor {x : K} (h : Outer p)
    (a : low7 p+multiplier K 2 2*x=0)
    (b : high9 p+multiplier K 3 2*x=0)
    (c : high11 p+multiplier K 4 2*x=0)
    (e : high13 p+multiplier K 5 2*x=0) : False := by
  apply h
  refine ⟨?_,?_,?_⟩
  · have f : p.b = (
      41620521600*(low7 p+multiplier K 2 2*x) +
      138750312960*(high9 p+multiplier K 3 2*x) +
      174588825600*(high11 p+multiplier K 4 2*x) +
      74156544000*(high13 p+multiplier K 5 2*x))/15133 := by
      rw [mult2,mult3,mult4,mult5]
      unfold low7 high9 high11 high13
      ring1
    rw [f,a,b,c,e]
    ring1
  · have f : p.p = (
      -1487801700*(low7 p+multiplier K 2 2*x) +
      -4829655600*(high9 p+multiplier K 3 2*x) +
      -5954256000*(high11 p+multiplier K 4 2*x) +
      -2488147200*(high13 p+multiplier K 5 2*x))/15133 := by
      rw [mult2,mult3,mult4,mult5]
      unfold low7 high9 high11 high13
      ring1
    rw [f,a,b,c,e]
    ring1
  · have f : p.e = (
      -34022605400*(low7 p+multiplier K 2 2*x) +
      -112791861280*(high9 p+multiplier K 3 2*x) +
      -141308225280*(high11 p+multiplier K 4 2*x) +
      -59809390080*(high13 p+multiplier K 5 2*x))/15133 := by
      rw [mult2,mult3,mult4,mult5]
      unfold low7 high9 high11 high13
      ring1
    rw [f,a,b,c,e]
    ring1

end

end LineMarks

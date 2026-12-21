module

public import LineVary.Probe

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [Field A] [Field K]
variable {I : Type} [Fintype I] {p : LineScale.Params A} {d : Table I A}

def rebase (f : A →+* K) (z : K) (p : LineScale.Params A) : LineScale.Params K :=
  ⟨f p.k,f p.n,z,f p.b,f p.a,f p.d,f p.p,f p.l,f p.e⟩

variable (f : A →+* K) (z : K)

lemma transfer (h : Data p d) : Data (rebase f z p) (push f d) := by
  cases h
  simp only [takeWith,Pi.one_apply,Pi.mul_apply,mul_one] at *
  constructor <;>
    simp only [takeWith,push,rebase,Pi.one_apply,Pi.mul_apply,mul_one,←map_mul,←map_sum,
      *,map_one,map_zero,map_neg]

def Live (p : LineScale.Params A) : Prop :=
  ¬(p.b=0 ∧ p.a=0 ∧ p.d=0 ∧ p.p=0 ∧ p.l=0 ∧ p.e=0)

lemma stays (h : Live p) : Live (rebase f z p) := by
  simpa only [Live,rebase,_root_.map_eq_zero] using h

end

end LineVary

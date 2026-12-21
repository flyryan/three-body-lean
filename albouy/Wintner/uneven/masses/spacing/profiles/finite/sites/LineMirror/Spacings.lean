module

public import LineMirror.Dense
public import LineBalance.Scale

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open LineCensus
variable {a b c : ℝ} {m : Label→ℝ}

/-- Use the reverse line with the endpoint labels interchanged. -/
lemma reverse (r : OptionAt m a b c) :
    OptionAt (m ∘ EqualStep.flip) c b a := by
  obtain ⟨G,g,I,q,w,U,x,d,t,h,l,o,k,s,y,z⟩:=r
  let σ:=EqualStep.flip
  have e (i) : angle (U ∘ σ) (-x) i= -angle U x (σ i) := by
    simp [Beam.angle]
  refine ⟨G,g,I,(fun r=>q r ∘ σ),(fun r=>w r ∘ σ),U ∘ σ,-x,
    Oar.transfer σ d,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [t] with r j using leanOn.slice j σ
  · rintro ⟨n,v,p⟩
    apply h
    refine ⟨n,v,fun r i a b=>?_⟩
    simpa using p r i (σ.symm a) (σ.symm b)
  · intro i j
    rw [e,e,neg_sub_neg,smul_neg,← neg_smul,neg_sub]
    exact l (σ i) (σ j)
  · simpa using o
  · intro i j hij
    rw [e,e,neg_lt_neg_iff]
    exact k (Fin.rev_lt_rev.mpr hij)
  · rw [e,e,neg_sub_neg]
    exact z
  · rw [e,e,neg_sub_neg]
    exact y
  · rw [e,e,neg_sub_neg]
    exact s

def first (a b : ℝ) := 2+2*b/a
def last (a b c : ℝ) := first a b+2*c/a

lemma normalized (r : OptionAt m a b c) (h : a≤c) :
    Possible (first a b) (last a b c) := by
  obtain ⟨ha,hb,hc⟩:=r.positive
  obtain ⟨G,_,I,q,w,U,x,d,t,k,l,_,_,s,y,z⟩:=r
  have e : 2≤2*c/a := (le_div_iff₀ ha).mpr (by linarith)
  refine ⟨lt_add_of_pos_right _ (by positivity),add_le_add_right e _,_,I,q,w,U,d,?_,t,k⟩
  intro i
  rw [l i 0,l 1 0,s,smul_smul]
  congr 1
  fin_cases i <;> norm_num [LineGuard.sites,first,last] <;> first | linarith | field_simp; linarith

end

end LineMirror

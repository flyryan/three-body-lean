import PhasePathRegular

/-! A rational identity checked near zero transfers to the other endpoint. -/
namespace Three.PhasePath
noncomputable section
open Filter Topology Polynomial
variable {f g w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ} {s v : ℝ}

lemma Regular.cont (a : Regular f) : ContinuousAt f 0 := by
  obtain ⟨p,q,n,_,h⟩:=a
  refine ((p.continuous.continuousAt).div q.continuous.continuousAt n).congr ?_
  filter_upwards [q.continuous.continuousAt.eventually_ne n] with t u
  exact (h t u).symm

lemma Regular.vanish (a : Regular f) (h : ∀ᶠ t in 𝓝 (0:ℝ), f t=0) : f 1=0 := by
  obtain ⟨p,q,n,k,d⟩:=a
  have r : {t|p.IsRoot t} ∈ 𝓝 (0:ℝ):=by
    filter_upwards [h,q.continuous.continuousAt.eventually_ne n] with t z u
    exact (div_eq_zero_iff.mp ((d t u).symm.trans z)).resolve_right u
  rw [d 1 k,p.eq_zero_of_infinite_isRoot (infinite_of_mem_nhds _ r),eval_zero,zero_div]

def line (a b t : ℝ) := a+t*(b-a)

@[simp] lemma start (a b : ℝ) : line a b 0=a := by simp [line]
@[simp] lemma finish (a b : ℝ) : line a b 1=b := by simp [line]

lemma path (a b : ℝ) : Regular (line a b) :=
  (Regular.const a).add (Regular.id.mul (Regular.const (b-a)))

end
end Three.PhasePath

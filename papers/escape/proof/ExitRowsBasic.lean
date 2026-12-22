import ExitSparseFinal

/-! Dependence among primitives tested with their time and constants held fixed. -/
namespace Three.ExitRows
noncomputable section
open ExitRate
variable {E ι : Type} [Field E] [Fintype ι] {s x : E} {D W : E → E} {f a : ι → E}


lemma total (h : Law D) (a : ι → E) : D (∑ i,a i)=∑ i,D (a i) :=
  Window.sum_iter h 1 a Finset.univ

def relation (D : E → E) (s : E) (f a : ι → E) :=
  ∀ W,variation D s W → ∑ i,a i * W (f i)=0

lemma relation.scale (p : relation D s f a) (x : E) :
    relation D s f (fun i=>x*a i) := by
  intro W w
  simpa only [Finset.mul_sum,← mul_assoc,mul_zero] using congrArg (x*·) (p W w)

lemma relation.constant (p : relation D s f a) (z : ∀ i,D (a i)=0) :
    rigid D s (∑ i,a i*f i) := by
  intro W w
  rw [total w.1]
  simp only [prodD w.1,fun i=>w.2.1 _ (z i),zero_mul,zero_add]
  exact p W w

end
end Three.ExitRows

import ExitRowsBasic

/-! The bracket with the clock derivative preserves the allowed variations. -/
namespace Three.ExitRows
noncomputable section
open ExitRate
variable {E ι : Type} [Field E] [Fintype ι] {s x : E} {D W : E → E} {f a : ι → E}


lemma relation.derivative (l : Law D) (t : D s=1) (g : ∀ i,rigid D s (D (f i)))
    (p : relation D s f a) : relation D s f (fun i=>D (a i)) := by
  intro W w
  have z:=congrArg D (p W w)
  rw [total l,l.zero] at z
  have h (i) : D (W (f i))=bracket D W (f i) := by
    rw [bracket,g i W w,sub_zero]
  simp only [prodD l,h,Finset.sum_add_distrib,p _ (w.commute l t),add_zero] at z
  exact z

def separates (D : E → E) (s : E) (f : ι → E) :=
  ∀ a : ι → E,(∀ i,D (a i)=0) → rigid D s (∑ i,a i*f i) → ∀ i,a i=0

end
end Three.ExitRows

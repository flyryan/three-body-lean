import ExitRowsSupport

/-! Constant-coefficient rigidity and failure of full row rank are equivalent. -/
namespace Three.ExitRows
noncomputable section
open ExitRate
variable {E ι : Type} [Field E] [Fintype ι] {s x : E} {D W : E → E} {f a : ι → E}


theorem independent (l : Law D) (t : D s=1) (g : ∀ i,rigid D s (D (f i)))
    (u : separates D s f) (p : relation D s f a) : ∀ i,a i=0 :=
  supported l t g u Finset.univ p (by simp)

theorem separates_iff (l : Law D) (t : D s=1) (g : ∀ i,rigid D s (D (f i))) :
    separates D s f ↔ ∀ a,relation D s f a → ∀ i,a i=0 := by
  refine ⟨fun u _ p=>independent l t g u p,?_⟩
  intro h b z u
  apply h b
  intro W w
  have q:=u _ w
  rw [total w.1] at q
  simpa only [prodD w.1,fun i=>w.2.1 _ (z i),zero_mul,zero_add] using q

end
end Three.ExitRows

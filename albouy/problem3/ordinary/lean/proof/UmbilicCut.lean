import UmbilicRegular

/-! At a prime over a polynomial zero, only expressions known to
belong to the chosen subring may multiply a vanishing expression. -/
namespace Three.Umbilic.Pole
noncomputable section
variable {E : Type} [Field E] {a b t : E} {D : E → E} {R : Subring E} {Q : Ideal R}

def Vanish (Q : Ideal R) (a : E) := ∃ v∈Q, (v:E)=a

namespace Vanish

lemma mem (k : a∈R) : Vanish Q a ↔ (⟨a,k⟩ : R)∈Q := by
  refine ⟨?_,fun j => ⟨_,j,rfl⟩⟩
  rintro ⟨v,j,rfl⟩
  exact j

lemma inside (v : Vanish Q a) : a∈R := by
  obtain ⟨x,_,rfl⟩ := v
  exact x.property

lemma zero (Q : Ideal R) : Vanish Q (0:E) := ⟨_,Q.zero_mem,rfl⟩
lemma add (v : Vanish Q a) (u : Vanish Q b) : Vanish Q (a+b) := by
  obtain ⟨x,h,rfl⟩ := v
  obtain ⟨y,k,rfl⟩ := u
  exact ⟨_,Q.add_mem h k,rfl⟩
lemma sub (v : Vanish Q a) (u : Vanish Q b) : Vanish Q (a-b) := by
  obtain ⟨x,h,rfl⟩ := v
  obtain ⟨y,k,rfl⟩ := u
  exact ⟨_,Q.sub_mem h k,rfl⟩
lemma mul (v : Vanish Q a) (k : b∈R) : Vanish Q (a*b) := by
  obtain ⟨x,h,rfl⟩ := v
  exact ⟨_,Q.mul_mem_right (⟨b,k⟩:R) h,rfl⟩
lemma lmul (v : Vanish Q a) (k : b∈R) : Vanish Q (b*a) := by rw [mul_comm];exact v.mul k
lemma power (v : Vanish Q a) (j : ℕ) : Vanish Q (a^(j+1)) := by
  rw [pow_succ];exact v.lmul (R.pow_mem v.inside j)
lemma split (v : Vanish Q (a*b)) (p : Q.IsPrime) (i : a∈R) (j : b∈R) :
    Vanish Q a ∨ Vanish Q b := by
  rw [mem i,mem j]
  exact p.mem_or_mem ((mem (R.mul_mem i j)).mp v)
lemma base (v : Vanish Q a) (p : Q.IsPrime) (d : Law D)
    (w : ∀ x, D x=0 → x∈R) (k : D a=0) : a=0 := by
  by_contra n
  have z := v.mul (w _ (killInv d k))
  rw [mul_inv_cancel₀ n] at z
  exact p.one_notMem ((mem R.one_mem).mp z)

end Vanish

theorem place (w : Regular D t R) : ∃ Q : Ideal R, Q.IsPrime ∧ Vanish Q t := by
  let v : R := ⟨t,w.2.1⟩
  have k : Ideal.span ({v} : Set R)≠⊤ := by
    intro h
    obtain ⟨u,e⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp h)
    exact w.2.2 u u.property (congrArg Subtype.val e)
  obtain ⟨Q,p,b⟩ := Ideal.exists_le_maximal _ k
  exact ⟨Q,p.isPrime,v,b (Ideal.subset_span (Set.mem_singleton v)),rfl⟩

#print axioms place
end
end Three.Umbilic.Pole

import BranchPrime

/-! A second square root at a branch point and contraction of odd powers. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E K : Type*} [Field E] [Field K] {S : Subring E} {u x y : E}
  {φ : E →+* K} {t : K}


lemma Parameter.independent (p : Parameter S u) (k : ∀ x, LogPole.Clears S u x)
    (r : t*t=φ u) : Separate φ.range t := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ e
  by_contra n
  have h : t=φ (-x/y) := by
    rw [map_div₀,map_neg]
    exact (eq_div_iff n).mpr (by linear_combination e)
  apply nonsquare p.mem p.red p.ne p.missing (k (-x/y))
  apply φ.injective
  rw [map_mul,←h,r]

def further (a : u∈S) (r : t*t=φ u) : Subring K :=
  root (S.map φ) t (show t*t∈S.map φ by rw [r];exact LogPole.across φ a)

lemma Parameter.lift (p : Parameter S u) (k : ∀ x, LogPole.Clears S u x)
    (r : t*t=φ u) : Parameter (further p.mem r) t := by
  have m : Parameter (S.map φ) (t*t) := r.symm ▸ p.across φ
  have h : S.map φ≤φ.range := fun _ ⟨x,_,e⟩ => ⟨x,e⟩
  exact m.branch (fun a l b v => p.independent k r a (h l) b (h v))

lemma lift_old (a : u∈S) (r : t*t=φ u) (h : x∈S) : φ x∈further a r :=
  old_mem _ (LogPole.across _ h)

lemma lift_clear (a : u∈S) (r : t*t=φ u) (k : LogPole.Clears S u x) :
    LogPole.Clears (further a r) t (φ x) :=
  over_root (fun _ h => old_mem _ h) r (map_clear φ k)

lemma Parameter.odd (p : Parameter S u) (k : ∀ x, LogPole.Clears S u x)
    (r : t*t=φ u) (l : t*φ x∈further p.mem r) : x∈S := by
  obtain ⟨_,⟨a,m,rfl⟩,_,⟨b,h,rfl⟩,e⟩ := l
  have c := (p.independent k r).coeff φ.range.zero_mem (show φ x∈φ.range from ⟨_,rfl⟩)
    (show φ a∈φ.range from ⟨_,rfl⟩) (show φ b∈φ.range from ⟨_,rfl⟩)
    (by linear_combination e)
  exact (φ.injective c.2).symm ▸ h

end
end Three.Branch

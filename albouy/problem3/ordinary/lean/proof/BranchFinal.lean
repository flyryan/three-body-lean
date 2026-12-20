import BranchFields

/-! The fifth-order estimate in the square-root variable implies integral order two below. -/
namespace Three.Branch
noncomputable section
open ZPlane ZPlane.Body SquareClasses LogPole
variable {E K : Type*} [Field E] [Field K] {S : Subring E} {u x y : E}
  {φ : E →+* K} {t : K}


theorem fifth (p : Parameter S u) (k : ∀ x, LogPole.Clears S u x)
    (r : t*t=φ u) (l : t^5*φ x∈further p.mem r) : u*u*x∈S := by
  apply p.odd k r
  rw [map_mul,map_mul,←r,show t*(t*t*(t*t)*φ x)=t^5*φ x by ring]
  exact l

theorem projected [CharZero E] {J : Type*} {ρ : J → E} {σ : J → E →+* E}
    {i : J} {I : Finset J} (f : Roots S ρ σ) (m : i∈I) (l : ρ i*ρ i*x∈join S ρ I)
    (k : ∀ j, σ j (ρ i*x)=ρ i*x) : ρ i*x∈S := by
  have a : ∀ j, σ j (ρ i*ρ i*(ρ i*x))=ρ i*ρ i*(ρ i*x) := by
    intro j
    rw [map_mul,f.fix j _ (f.sq i),k]
  have h : ρ i*ρ i*(ρ i*x)∈join S ρ I := by
    rw [mul_left_comm]
    exact (join S ρ I).mul_mem (member S ρ m) l
  have b := descend f h a
  obtain ⟨y,y₁,y₂⟩ := branch_down f m b ⟨_,l,by ring⟩
  exact (mul_left_cancel₀ (mul_ne_zero (f.ne i) (f.ne i)) y₂).symm ▸ y₁

end
end Three.Branch

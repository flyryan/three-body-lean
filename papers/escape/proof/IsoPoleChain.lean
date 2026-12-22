import IsoPoleCoordinate

/-! A finite module over a Noetherian ring cannot contain all powers of a missing inverse. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


theorem all_powers [IsNoetherianRing A] {M : Submodule A E}
    (f : M.FG) (wt : w∈A) (h : w*v=1) (i : ∀ n : ℕ,v^n∈M) : v∈A := by
  have : IsNoetherian A M := isNoetherian_of_fg_of_noetherian M f
  let a : ℕ → M := fun n => ⟨v^n,i n⟩
  let b : ℕ → Submodule A M := fun n=>Submodule.span A {a n}
  have r : Monotone b := monotone_nat_of_le_succ (by
    intro n
    apply Submodule.span_le.mpr
    apply Set.singleton_subset_iff.mpr
    apply Submodule.mem_span_singleton.mpr
    refine ⟨⟨w,wt⟩,Subtype.ext ?_⟩
    change w*v^(n+1)=v^n
    rw [pow_succ',←mul_assoc,h,one_mul])
  obtain ⟨n,y⟩:=monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A M) ⟨b,r⟩
  have u : b n=b (n+1):=y _ (Nat.le_succ _)
  have l : a (n+1)∈b n := u.symm ▸
    (show a (n+1)∈b (n+1) from Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨s,e⟩:=Submodule.mem_span_singleton.mp l
  have t:=congrArg Subtype.val e
  change s.val*v^n=v^(n+1) at t
  rw [pow_succ'] at t
  have nv : v≠0:=right_ne_zero_of_mul_eq_one h
  exact (mul_right_cancel₀ (pow_ne_zero n nv) t) ▸ s.property

end
end Three.IsoPole

import SpacePlaceFinal

/-! Scaled residue data before differentiating the test. -/
namespace Three.SpaceJet
noncomputable section
open Three RatioLocal SpaceRows SpacePlace 
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {C : SpaceRows.Row E}
  {α β γ θ κ φ ρ ω χ ψ σ τ δ ξ ζ η ι μ : Base V} {n m : ℕ}


structure Scale (V : ValuationSubring E) (t : E) (τ : Base V)
    (w : E) (ω : Base V) : Prop where
  read : Read V t τ
  moving : Read V (t*w) ω
  nz : τ≠0 ∨ ω≠0

lemma scale (V : ValuationSubring E) (w : E) :
    ∃ t τ ω, Scale V t τ w ω := by
  by_cases h : w∈V
  · obtain ⟨ω,k⟩:=Read.choose h
    exact ⟨1,1,ω,Read.one V,by rwa [one_mul],Or.inl one_ne_zero⟩
  have n : w≠0:=fun a=>h (a.symm ▸ V.zero_mem)
  refine ⟨w⁻¹,0,1,?_,?_,Or.inr one_ne_zero⟩
  · exact (Read.small V).mpr (V.inv_mem_nonunits_iff.mpr (Or.inr h))
  rw [inv_mul_cancel₀ n]
  exact Read.one V

def Term (V : ValuationSubring E) (t : E) (n : ℕ) (x : E) (α : Base V) :=
  Read V (t^n*x) α

lemma Term.plain (a : Read V x α) : Term V t 0 x α := by
  simpa [Term] using a

lemma Term.byScale (a : Read V (t*x) α) : Term V t 1 x α := by
  simpa [Term] using a

lemma Term.vanish (a : Term V t n x α) (h : x=0) : α=0 :=
  Read.vanish a (by rw [h,mul_zero])

lemma Term.congr (d : Term V t n x α) (h : x=y) (k : α=β) :
    Term V t n y β := h ▸ k ▸ d

lemma Term.add (h : Term V t n x α) (k : Term V t n y β) : Term V t n (x+y) (α+β) := by
  unfold Term
  rw [mul_add]
  exact Read.add h k

lemma Term.sub (h : Term V t n x α) (k : Term V t n y β) : Term V t n (x-y) (α-β) := by
  unfold Term
  rw [mul_sub]
  exact Read.sub h k

lemma Term.mul (h : Term V t n x α) (k : Term V t m y β) : Term V t (n+m) (x*y) (α*β) := by
  unfold Term
  rw [pow_add,mul_mul_mul_comm]
  exact Read.mul h k

lemma Term.bump (h : Term V t n x α) (k : Read V t τ) : Term V t (n+1) x (τ*α) := by
  unfold Term
  rw [pow_succ',mul_assoc]
  exact Read.mul k h

lemma Term.zero (V : ValuationSubring E) (n : ℕ) (t : E) : Term V t n 0 0 := by
  unfold Term
  rw [mul_zero]
  exact Read.nil V

end
end Three.SpaceJet

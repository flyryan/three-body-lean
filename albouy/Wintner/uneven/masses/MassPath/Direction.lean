module

public import MassPath.Line

@[expose] public section
noncomputable section
namespace MassPath
open LineOpen Four LineGuard Set Filter Topology
open scoped Matrix Classical

open MvPolynomial

/-- One level set of the grid estimate. -/
theorem nonzero {P : Equation} (h : P≠0) {S : Finset ℝ} (b : degree P<S.card) :
    ∃ x : Triple, (∀ i,x i∈S) ∧ aeval x P≠0 := by
  by_contra! e
  have u : cube (n:=3) S ⊆ zeros P S :=
    fun _ hi=> Finset.mem_filter.mpr ⟨hi,e _ (Fintype.mem_piFinset.mp hi)⟩
  have v := (Finset.card_le_card u).trans (finite_count P h S)
  rw [cube,Fintype.card_piFinset_const,pow_succ'] at v
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right b (pow_pos (Nat.zero_lt_of_lt b) 2))) v

def options (n : ℕ) := (Finset.range (n+1)).image (fun k : ℕ=>(k:ℝ)+1)

theorem num_options (n : ℕ) : (options n).card=n+1 := by
  unfold options
  rw [Finset.card_image_of_injective,Finset.card_range]
  exact fun _ _ h=>Nat.cast_injective (add_right_cancel h)

def slope (v : Fin 4→ℕ) : Vec ℝ := fun i=>(v i:ℝ)

theorem small {P : Equation} (h : P≠0) : ∃ v : Fin 4→ℕ, v 0=1 ∧
    (∀ i,0<v i ∧ v i≤degree P+1) ∧ slope v∈region P := by
  obtain ⟨x,u,e⟩:=nonzero h (S:=options (degree P)) (by rw [num_options];exact Nat.lt_succ_self _)
  choose f h₁ h₂ using fun j=>Finset.mem_image.mp (u j)
  let v : Fin 4→ℕ:=Fin.cons 1 (fun i=>f i+1)
  have k : slope v 0=1 := Nat.cast_one
  refine ⟨v,rfl,fun i=>?_,by rw [k];exact one_ne_zero,?_⟩
  · refine Fin.cases (by change 0<1 ∧ 1≤degree P+1;omega) (fun j=>?_) i
    simp only [v,Fin.cons_succ]
    exact ⟨Nat.succ_pos _,Finset.mem_range.mp (h₁ j)⟩
  · rw [show ratios (slope v)=x from ?_]
    · exact e
    funext i
    rw [ratios,k,div_one]
    simpa only [v,slope,Fin.cons_succ,Nat.cast_add,Nat.cast_one] using h₂ i

end MassPath

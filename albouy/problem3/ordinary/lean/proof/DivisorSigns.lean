import DivisorInertia

/-! Sign actions on the whole field and the ring at each finite prime. -/
namespace Three.Divisor
noncomputable section
open ZPlane ZPlane.Body Charted MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable [CharZero K] (M : P.Model ι.range) (h : Prime p)
include M h


omit h in
lemma signs : ∃ σ, Branch.Roots M.cart P.ρ σ := by
  choose σ k l using (M.generated M.inside).sign M.inside.field M.indep
  exact ⟨σ,M.mem_q,M.good.nr,k,fun i => by rw [l,ite_eq_left rfl],
    fun i j s => by rw [l,ite_eq_right s]⟩

lemma below : ringAt ι P.cols h ≤ M.cart := Locus.atPrime_cart M.table_injective h

lemma clear (x : K) (b : x∈M.cart) :
    LogPole.Clears (ringAt ι P.cols h) (P.table ι p) x :=
  Locus.clear M.table_injective h b

variable {σ : Fin 3 → K →+* K} (s : Branch.Roots M.cart P.ρ σ)
include s

lemma finite_signs : Branch.Roots (ringAt ι P.cols h) P.ρ σ :=
  ⟨side M h,s.ne,fun i x m => s.fix i x (below M h m),s.neg,s.other⟩

lemma ordinary_ring (v : UnitsAt (ringAt ι P.cols h) P.ρ) :
    Branch.Parameter (cover (ringAt ι P.cols h) P.ρ) (P.table ι p) ∧
    ∀ x, LogPole.Clears (cover (ringAt ι P.cols h) P.ρ) (P.table ι p) x :=
  Branch.regular_cover (finite_signs M h s) (M.generated M.inside) M.inside.field M.indep
    (parameter M h) (clear M h) v.inv

lemma binary_ring (n : (P.q i)⁻¹∉ringAt ι P.cols h) :
    Branch.Parameter (cover (ringAt ι P.cols h) P.ρ) (P.ρ i) ∧
    ∀ x, LogPole.Clears (cover (ringAt ι P.cols h) P.ρ) (P.ρ i) x := by
  have b := simple M h n
  exact Branch.branch_cover (finite_signs M h s) (M.generated M.inside) M.inside.field M.indep
    (b.parameter (parameter M h)) (fun x j => b.clear (clear M h x j)) (branch M h n).inv

end
end Three.Divisor

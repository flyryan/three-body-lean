import ExitSheetFinal

/-! A single sign change in an arbitrary finite family of positive
quadratics. Only the chosen quadratic needs to be isolated. -/
namespace Three.DoubleFlips
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineChart LinePolynomial LineConjugates
open ExitPulse ExitFlip ExitSigns
variable {K R E ι : Type} [Field K] [Field R] [Field E] [CharZero K]
  [Algebra R E] [FiniteDimensional R E] [IsGalois R E]
  {s : E} {i : K →+* E} {j : FieldOf K →+* E}
  {r : ι → E} {a b : ι → K} {l : ι}

theorem partial_flip (base : Base R j) (m : Param i s j) {α : K}
    (q : ∀ e, r e^2=normSq s (i (a e)) (i (b e))) (n : ∀ e,r e≠0)
    (h : (α+a l)^2+b l=0) (u : α+a l≠0)
    (sep : ∀ e,e≠l → (α+a e)^2+b e≠0)
    (S : Finset ι) (miss : l∉S) {t : K[X]} {x : E}
    (w : eval α t≠0) (g : x^2=polyMap j t) (p : x≠0) :
    ∃ σ : E ≃ₐ[R] E,(∀ e∈S,σ (r e)=r e) ∧ σ (r l/x)= -(r l/x) := by
  classical
  induction S using Finset.induction_on generalizing t x with
  | empty =>
    have y : x^2∈j.fieldRange := by rw [g]; exact ⟨_,rfl⟩
    obtain ⟨σ,z⟩ := change base (nonsquare m h u w (q l) g p)
      (by rw [div_pow,q];exact j.fieldRange.div_mem (basic m _ _) y)
    exact ⟨σ,by simp,z⟩
  | @insert e S _ ih =>
    simp only [Finset.mem_insert,not_or] at miss
    have y : r e^2∈j.fieldRange := by rw [q];exact basic m _ _
    have tw : eval α (t*sqLine (a e) (b e))≠0 := by
      simpa only [eval_mul,sqLine,eval_add,eval_pow,eval_X,eval_C] using
        mul_ne_zero w (sep e (Ne.symm miss.1))
    have tg : (x*r e)^2=polyMap j (t*sqLine (a e) (b e)) := by
      rw [mul_pow,g,q,map_mul,ExitFlip.parameter m]
    have comp (σ τ : E ≃ₐ[R] E) (z : ∀ f∈S,σ (r f)=r f)
        (v : ∀ f∈S,τ (r f)=r f) : ∀ f∈S,(σ.trans τ) (r f)=r f := by
      intro f hf
      rw [AlgEquiv.trans_apply,z f hf,v f hf]
    have next := ih miss.2 tw tg (mul_ne_zero p (n e))
    rw [show r l / (x * r e) = r l / x / r e by ring] at next
    obtain ⟨σ,d,z,o⟩ := keep (fun σ : E ≃ₐ[R] E => ∀ f∈S,σ (r f)=r f)
      comp (n e) (signed base y) (ih miss.2 w g p) next
    refine ⟨σ,?_,z⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|v
    · exact o
    exact d f v

theorem single [Fintype ι] [IsAlgClosed K] (base : Base R j) (m : Param i s j)
    (k : ℝ →+* K) {A B : ι → ℝ}
    (q : ∀ e, r e^2=normSq s (i (k (A e))) (i (k (B e)))) (n : ∀ e,r e≠0)
    (pos : 0<B l) (sep : ∀ e,e≠l → A l≠A e ∨ B l≠B e) :
    ∃ σ : E ≃ₐ[R] E,σ (r l)= -r l ∧ ∀ e,e≠l → σ (r e)=r e := by
  classical
  obtain ⟨α,y⟩ := IsAlgClosed.exists_pow_nat_eq (-k (B l)) (show 0<2 by decide)
  have h : (α-k (A l)+k (A l))^2+k (B l)=0 := by rw [sub_add_cancel,y,neg_add_cancel]
  have u : α-k (A l)+k (A l)≠0 := by
    rw [sub_add_cancel]
    simpa using nonreal k pos y 0
  obtain ⟨σ,v,d⟩ := partial_flip (a:=k ∘ A) (b:=k ∘ B) (l:=l) base m q n h u
    (fun e he => avoids k pos y (sep e he)) (Finset.univ.erase l) (by simp)
    (t:=1) (x:=1) (by simp) (by simp) one_ne_zero
  exact ⟨σ,by simpa using d,fun e he => v e (by simp [he])⟩

end
end Three.DoubleFlips

import RateInputFinal

/-! A single sum of squares for the allowed velocities at one placement. -/
namespace Three.RateModel
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateInput BoundaryFocus
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ} {N : ℕ}


scoped instance edgeCount : Fintype Edge := ⟨{.x,.y,.z},by intro e; cases e <;> simp⟩

def target (m : Data) (h : ℝ) (p : Fin N → CartesianRing) : Test :=
  (energyTest m h)^2 + ((∑ e : Edge,(RateInput.distance e)^2) + (∑ i,(cart (p i))^2))

lemma squares {α : Type} [Fintype α] (u : α → ℝ) :
    (∑ i,(u i)^2)=0 ↔ ∀ i,u i=0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _=>_root_.sq_nonneg _)]
  simp only [Finset.mem_univ,forall_const,sq_eq_zero_iff]

lemma roots (q : Triple) (x : Vars → ℝ) (m : Data) (h : ℝ) (p : Fin N → CartesianRing) :
    read q x (target m h p)=0 ↔
    correct q x ∧ m.energy q (m.body (lift x))=h ∧
      ∀ i,eval (cartVars (q,m.body (lift x))) (p i)=0 := by
  simp only [target,map_add,map_pow,map_sum]
  have t : ∀ u:ℝ,∀ a b:ℝ,0≤a → 0≤b → (u^2+(a+b)=0 ↔ a=0 ∧ u=0 ∧ b=0) := by
    intro u a b g k
    rw [add_eq_zero_iff_of_nonneg (_root_.sq_nonneg _) (add_nonneg g k),
      add_eq_zero_iff_of_nonneg g k,sq_eq_zero_iff,and_left_comm]
  rw [t _ _ _ (Finset.sum_nonneg (fun _ _=>_root_.sq_nonneg _))
    (Finset.sum_nonneg (fun _ _=>_root_.sq_nonneg _)),
    squares (fun e=>read q x (RateInput.distance e)),squares (fun i=>read q x (cart (p i)))]
  refine and_congr_right fun a=>?_
  rw [energy_eq a]
  exact and_congr_right fun _=>forall_congr' fun i=>
    iff_of_eq (congrArg (·=0) (DFunLike.congr_fun (cart_eq q x m) (p i)))

end
end Three.RateModel

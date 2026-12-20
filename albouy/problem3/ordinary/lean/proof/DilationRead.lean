import DilationForces

/-! The relative vector field evaluates to exactly the matrix deformation used in the rigidity theorem. -/
namespace Three.Dilation
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre


lemma matrix_force (m : Data) (φ : Phase →+* E) :
    φ ∘ (m.derivative ∘ velocity)=
      Rigidity.pull m (φ.comp sc) (factors m φ) (φ ∘ position) := by
  have a : φ ∘ (m.derivative ∘ edgeV .x)=_ :=
    (congrArg (fun v => φ ∘ v) m.force_left).trans (force_sum φ m.cl_coupling)
  have b : φ ∘ (m.derivative ∘ edgeV .y)=_ :=
    (congrArg (fun v => φ ∘ v) m.force_right).trans (force_sum φ m.cr_coupling)
  funext k
  rcases k with i|i
  · refine (congrFun a i).trans ?_
    simp only [Rigidity.pull,mix,aa,ab,pack,Sum.elim_inl,Data.leftMass,map_add,map_neg,
      Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine (congrFun b i).trans ?_
  simp only [Rigidity.pull,mix,ba,bb,pack,Sum.elim_inr,Data.rightMass,map_add,map_neg,
    Pi.add_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma read_newton [LinearOrder E] (w : Ruler.At m h ℓ S φ)
    (n : ∃ r∈S, area r≠0) (p : ∀ i, 0<φ (rootVar i)) :
    Rigidity.Newton m (φ.comp sc) (φ ∘ position) (φ ∘ rootVar) (factors m φ) := by
  refine ⟨Jacobi.triangle w.valid w.kernel n,fun i => ?_,p,fun i => ?_⟩
  · have u : φ ∘ edgeP i=B i (φ ∘ position) := by
      rw [←position_edge]
      exact Axial.hom φ i false position
    rw [Rigidity.square,←u,←map_dot,←root_square,map_mul,sq]
    rfl
  exact div_mul_cancel₀ _ (pow_ne_zero 3 (p i).ne')

end
end Three.Dilation

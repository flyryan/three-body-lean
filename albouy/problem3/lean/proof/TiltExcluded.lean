import TiltFamilies

/-! Any persistent direction equation excluding the angular direction
costs at least seven, even for mixed-dimensional algebraic families. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  (s : S ⊆ m.shell h ℓ) (l : ℓ≠0) (c : m.algebraicOnEnergy h S) (u : m.Persists S)

include s l c u
theorem tilt_cost {F : Normals} (y : eval ℓ F≠0)
    (b : ∀ r∈S, ∀ t : ℝ, eval (t • area r) F=0) :
    7≤(cartEquations S).height := by
  obtain ⟨A⟩ := Frame.axes ℓ
  obtain ⟨x,e⟩ := recover A.hi A.il
  have w : planeRelation S := ⟨F,⟨x,A.i,by rw [e];exact y⟩,b⟩
  have d := closed_six (plane_proper s w) l u c
  rw [Ideal.height_eq_inf_minimalPrimes]
  refine le_iInf₂ fun Q q => ?_
  rw [show (7:ℕ∞)=6+1 by norm_num]
  apply (ENat.add_one_le_iff (by simp)).mpr
  by_contra! k
  have z := cartPiece_equations s q
  have p : (cartEquations (cartPiece S Q)).IsPrime := by rw [z];exact q.1.1
  have t : (cartEquations (cartPiece S Q)).height=6 := by
    rw [z];exact le_antisymm k (d.trans (Ideal.height_mono q.1.2))
  have i := (persists_pieces s c).mp u Q q
  obtain ⟨r,j,v⟩ := six_on_piece s u q k
  have n := Tilt.normal (cartPiece_sub s Q) p t i l (plane_sub (fun _ a => a.1) w) r j
  obtain ⟨a,g⟩ := Restriction.parallel l n
  have f : a≠0 := fun x => v (by rw [g,x,zero_smul])
  have o := b _ j.1 a⁻¹
  rw [g,smul_smul,inv_mul_cancel₀ f,one_smul] at o
  exact y o

end
end Three.RealPhase.Data

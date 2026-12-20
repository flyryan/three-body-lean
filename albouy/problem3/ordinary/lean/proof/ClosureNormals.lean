import CurveFinal

/-! The zero directions of a homogeneous polynomial, normalized to a compact set of unit normals. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


def unitZeros (F : Normals) := {n : V ℝ | n ⋆₃ n=1 ∧ eval n F=0}

lemma continuous_normal (F : Normals) : Continuous (fun n : V ℝ => eval n F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp only [eval_C];exact continuous_const
  | add f g k j => simp only [map_add];exact k.add j
  | mul_X f i k => simp only [map_mul,eval_X];exact k.mul (continuous_apply _)

lemma compact (F : Normals) : IsCompact (unitZeros F) := by
  have a : Continuous (fun n : V ℝ => n ⋆₃ n) := by unfold dot3;fun_prop
  have c : IsClosed (unitZeros F) :=
    (isClosed_eq a continuous_const).inter (isClosed_eq (continuous_normal F) continuous_const)
  have b : IsCompact {n : V ℝ | ∀ i, n i∈Set.Icc (-1 : ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  apply b.of_isClosed_subset c
  rintro n ⟨k,_⟩ i
  have d (j : Fin 3) := _root_.sq_nonneg (n j)
  unfold dot3 at k
  fin_cases i <;> constructor <;> dsimp <;> nlinarith [d 0,d 1,d 2]

lemma normalized (a : F.IsHomogeneous d) (z : n≠0) (g : eval n F=0) :
    (len n)⁻¹ • n ∈unitZeros F := by
  have b := (length_pos_iff n).mpr z
  have s : len n ^ 2=n ⋆₃ n := Real.sq_sqrt (norm_positive z).le
  constructor
  · rw [mul_dot,dot_mul,←s]
    field_simp
  rw [a.eval_smul,g,mul_zero]

lemma nonzero (a : n∈unitZeros F) : n≠0 := by
  intro u
  have b := a.1
  rw [u,zero_dot] at b
  exact zero_ne_one b

end
end Three.Closure

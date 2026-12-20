import PlaneChart

/-! Independent translations in the two momentum columns. -/
namespace Three.RealPhase.Data
noncomputable section
variable (m : Data) (a b : V Phase)
def impulse := derivVec (pack (m.c11 • a-m.c12 • b) (m.c22 • b-m.c12 • a))

lemma impulse_law : Law (m.impulse a b) := deriv_law _
lemma impulse_const (r) : m.impulse a b (sc r)=0 := derivVec_C _ _
lemma impulse_q (i) : m.impulse a b (position i)=0 := derivVec_C _ _
lemma impulse_ve1 : m.impulse a b ∘ edgeV .x = m.c11 • a-m.c12 • b :=
  funext fun i => derivVec_X _ (Sum.inl i)
lemma impulse_ve2 : m.impulse a b ∘ edgeV .y = m.c22 • b-m.c12 • a :=
  funext fun i => derivVec_X _ (Sum.inr i)
lemma impulse_plane : m.impulse a b planeEq=0 := by
  have h (e i) : m.impulse a b (edgeP e i)=0 := derivVec_C _ _
  rw [planeEq,(m.impulse_law a b).sub,prodD (m.impulse_law a b),prodD (m.impulse_law a b)]
  simp [h]

lemma impulse_scalar (x : V Phase) (r) :
    m.impulse a b ∘ (sc r • x) = sc r • (m.impulse a b ∘ x) := by
  rw [dif_smul (m.impulse_law a b),m.impulse_const,zero_smul,zero_add]
lemma impulse_1 : m.impulse a b ∘ m.P₁=a := by
  change m.impulse a b ∘ (sc m.det⁻¹ • (m.c22 • edgeV .x+m.c12 • edgeV .y))=a
  rw [m.impulse_scalar,dif_add (m.impulse_law a b),c22,c12,m.impulse_scalar,m.impulse_scalar,
    m.impulse_ve1,m.impulse_ve2]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  unfold c11 c12 c22
  have k := m.det_unit
  unfold c11 c12 c22 at k
  linear_combination a i*k
lemma impulse_2 : m.impulse a b ∘ m.P₂=b := by
  change m.impulse a b ∘ (sc m.det⁻¹ • (m.c12 • edgeV .x+m.c11 • edgeV .y))=b
  rw [m.impulse_scalar,dif_add (m.impulse_law a b),c11,c12,m.impulse_scalar,m.impulse_scalar,
    m.impulse_ve1,m.impulse_ve2]
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  unfold c11 c12 c22
  have k := m.det_unit
  unfold c11 c12 c22 at k
  linear_combination b i*k

lemma impulse_H (h : ℝ) : m.impulse a b (m.H-sc h)=edgeV .x ⋆₃ a+edgeV .y ⋆₃ b := by
  rw [(m.impulse_law a b).sub,m.impulse_const,sub_zero,
    m.variation_H (m.impulse_law a b) (m.impulse_const a b) (m.impulse_q a b),
    m.impulse_1,m.impulse_2]
  rfl
lemma impulse_L (i) : m.impulse a b (m.L i)=(edgeP .x ×₃ a+edgeP .y ×₃ b) i := by
  have t := m.variation_L (m.impulse_law a b) (m.impulse_q a b)
  rw [m.impulse_1,m.impulse_2] at t
  exact congrFun t i

open Symmetry
lemma gain {D : Phase → Phase} {P : Ideal Phase} (d : Law D) (p : P.IsPrime)
    {a} (i : a∈P) (j : D a∉P) {n : ℕ∞}
    (t : (core d P).IsPrime → core d P≤P → n≤(core d P).height) : n+1≤P.height := by
  have k := core_prime sc d p
  exact (add_le_add_left (t k (core_le _ _)) _).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime (proper_core d i j))

end
end Three.RealPhase.Data

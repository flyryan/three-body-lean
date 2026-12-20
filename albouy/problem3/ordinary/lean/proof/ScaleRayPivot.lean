import ScaleRayLine

/-! Lifting the kernel of an infinite row matrix by clearing a single pivot. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {ι : Type} [Fintype ι] {R : ℕ → ℝ → ι → ℝ}


/-- Extend every solution outside the finite set, allowing polynomial denominators. -/
def Lifts (R : ℕ → ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ w : ι → ℝ, (∀ n, R n t ⬝ᵥ w = 0) →
  ∃ b : ℝ, b ≠ 0 ∧ ∃ f : ℝ → ι → ℝ, (∀ i, Regular (fun x => f x i)) ∧
    (∀ x : ℝ, 0 < x → ∀ n, R n x ⬝ᵥ f x = 0) ∧ f t = b • w

theorem Lifts.zero (h : ∀ n x, 0 < x → ∀ i, R n x i = 0) (t : ℝ) : Lifts R t := by
  intro w _
  refine ⟨1,one_ne_zero,fun _ => w,fun i => .const _,?_,(one_smul ℝ w).symm⟩
  intro x a n
  simp [dotProduct,h n x a]

def eliminate (R : ℕ → ℝ → ι → ℝ) (p : ℕ) (i : ι) (n : ℕ) (x : ℝ) : ι → ℝ :=
  R p x i • R n x - R n x i • R p x

omit [Fintype ι] in
theorem regularEntry (h : ∀ n i, Regular (fun x => R n x i)) (p : ℕ) (i : ι) :
    ∀ n j, Regular (fun x => eliminate R p i n x j) := by
  intro n j
  exact ((h p i).mul (h n j)).sub ((h n i).mul (h p j))

omit [Fintype ι] in
theorem eliminate_zero (R : ℕ → ℝ → ι → ℝ) (n p : ℕ) (i : ι) (x : ℝ) :
    eliminate R p i n x i = 0 := by
  simp only [eliminate, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,mul_comm,sub_self]

theorem Regular.pair {r f : ℝ → ι → ℝ}
    (h : ∀ j, Regular (fun x => r x j)) (k : ∀ j, Regular (fun x => f x j)) :
    Regular (fun x => r x ⬝ᵥ f x) :=
  Regular.sum (u:=fun j x => r x j * f x j) (fun i _ => (h i).mul (k i))

theorem Lifts.back (h : ∀ n j, Regular (fun x => R n x j)) {p : ℕ} {i : ι} {t : ℝ}
    (w : Lifts (eliminate R p i) t) (d : R p t i ≠ 0) : Lifts R t := by
  classical
  intro u a
  have z (n) : eliminate R p i n t ⬝ᵥ u = 0 := by
    simp only [eliminate, sub_dotProduct, smul_dotProduct, a, smul_zero, sub_self]
  obtain ⟨b,ne,f,g,k,e⟩ := w u z
  refine ⟨R p t i * b,mul_ne_zero d ne,
    fun x => R p x i • f x - (R p x ⬝ᵥ f x) • Pi.single i (1 : ℝ),?_,?_,?_⟩
  · intro j
    exact ((h p i).mul (g j)).sub ((Regular.pair (h p) g).mul (.const _))
  · intro x hx n
    have q := k x hx n
    simp only [eliminate, sub_dotProduct, smul_dotProduct,smul_eq_mul] at q
    simp only [dotProduct_sub,dotProduct_smul,dotProduct_single,mul_one,smul_eq_mul]
    rw [mul_comm (R p x ⬝ᵥ f x)]
    exact q
  · simp only [e,dotProduct_smul,a,smul_zero,zero_smul,sub_zero,mul_smul]

end
end Three.ScaleRay

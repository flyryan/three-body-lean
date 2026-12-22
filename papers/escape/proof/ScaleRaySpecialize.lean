import ScaleRayReduce

/-! Product specialisation including a repeated or zero target root. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
variable {ι : Type} (a b : ι → ℝ → ℝ → ℝ)

def Tests (s : Finset ι) (x y : ℝ) (z : ι → ℝ) : Prop :=
  (∀ i ∈ s, (z i)^2 = a i x y*z i + b i x y) ∧ (∀ i ∉ s, z i = 0)

def SplitAt (x y : ℝ) : Prop :=
  ∀ i, ∃ t r : ℝ, t ≠ r ∧ t^2 = a i x y*t+b i x y ∧ r^2 = a i x y*r+b i x y

variable {a b} {x₀ y₀ : ℝ} {f : Term ι}

theorem Tests.more [DecidableEq ι] {s : Finset ι} {x y t : ℝ} {z : ι → ℝ} {i : ι}
    (h : Tests a b s x y z) (e : t^2=a i x y*t+b i x y) :
    Tests a b (insert i s) x y (Function.update z i t) := by
  constructor
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|k
    · simpa using e
    by_cases q : j = i
    · subst j
      simpa using e
    simpa only [Function.update_of_ne q] using h.1 j k
  · intro j hj
    rw [Finset.mem_insert,not_or] at hj
    rw [Function.update_of_ne hj.1]
    exact h.2 j hj.2

theorem specialize_aux (A : ∀ i, Coeff (a i)) (B : ∀ i, Coeff (b i))
    (d : ∀ᶠ y in atTop, ∀ᶠ x in atTop, SplitAt a b x y)
    (sx : 0 < x₀) (sy : 0 < y₀) (v : ∀ i, b i x₀ y₀ = 0)
    (s : Finset ι) (p : Formula f)
    (q : ∀ᶠ y in atTop, ∀ᶠ x in atTop, ∀ z, Tests a b s x y z → f x y z = 0) :
    f x₀ y₀ 0 = 0 := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    apply (p.fixed 0).unique _ sx sy
    filter_upwards [q] with y l
    filter_upwards [l] with x h
    exact h 0 (by simp [Tests])
  | @insert i s e ih =>
    obtain ⟨g,r,G,_,m⟩ := p.reduce i (A i) (B i)
    have P : g x₀ y₀ 0 = 0 := by
      apply ih G
      filter_upwards [d,q] with y c j
      filter_upwards [c,j] with x u k
      intro z w
      apply twoZeros (u i) (v:=r x y z)
      intro t b₀
      rw [←m x y z t b₀ (w.2 i e)]
      exact k _ (w.more b₀)
    have T := m x₀ y₀ 0 0 (by simp [v]) rfl
    have l : Function.update (0 : ι → ℝ) i 0 = 0 := Function.update_eq_self i _
    simpa only [l,P,zero_mul,add_zero] using T

theorem specialize [Fintype ι] (A : ∀ i, Coeff (a i)) (B : ∀ i, Coeff (b i))
    (d : ∀ᶠ y in atTop, ∀ᶠ x in atTop, SplitAt a b x y)
    (sx : 0 < x₀) (sy : 0 < y₀) (v : ∀ i, b i x₀ y₀ = 0) (p : Formula f)
    (q : ∀ᶠ y in atTop, ∀ᶠ x in atTop,
      ∀ z : ι → ℝ, (∀ i, (z i)^2 = a i x y*z i + b i x y) → f x y z = 0) :
    f x₀ y₀ 0 = 0 := by
  apply specialize_aux A B d sx sy v Finset.univ p
  simpa [Tests] using q

end
end Three.ScaleRay

import CurveHeight

/-! In the height-five case choose a triangle whose supporting plane avoids any prescribed finite set of normals. -/
namespace Three.Curve
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}


def test (n : V ℝ) := (C ∘ n) ⋆₃ Yd

lemma test_read (n u v : V ℝ) : eval (pack u v) (test n)=n ⋆₃ v := by
  rw [test,map_dot,show eval (pack u v) ∘ (C ∘ n : V R)=n from funext fun _ => eval_C _,
    show eval (pack u v) ∘ Yd=v from funext fun _ => eval_X _]

lemma test_out (w : Case m h S) (b : n≠0) : test n∉positionEquations S := by
  intro v
  have a := w.at_line n 0 1 (test n) v
  rw [test_read,one_smul] at a
  exact (norm_positive b).ne' a

lemma avoid (w : Case m h S) (T : Finset (V ℝ)) (k : ∀ n∈T, n≠0) :
    ∃ f : R, f∉positionEquations S ∧ ∀ r∈S, eval r.1.pair f≠0 →
      ∀ n∈T, n ⋆₃ (r.1.c-r.1.b)≠0 := by
  classical
  have p := Tilt.pos_prime w.shell w.prime
  induction T using Finset.induction_on with
  | empty => exact ⟨1,p.one_notMem,by simp⟩
  | @insert n T _ ih =>
    obtain ⟨f,j,u⟩ := ih (fun _ i => k _ (Finset.mem_insert_of_mem i))
    refine ⟨test n*f,p.mul_notMem (test_out w (k _ (Finset.mem_insert_self _ _))) j,?_⟩
    intro r a e t g
    rw [map_mul] at e
    rcases Finset.mem_insert.mp g with rfl|i
    · rw [Triple.pair,test_read] at e
      exact left_ne_zero_of_mul e
    exact u r a (right_ne_zero_of_mul e) t i

end
end Three.Curve

import EndShiftRing

/-! Two ordinary motions agree in the sense of the logarithmic shift at one separated end. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

def ray (σ : ℝ) (I : Set ℝ) := ∀ t : ℝ, 0≤t → σ*t ∈ I

lemma ray.zero (i : ray σ I) : (0:ℝ)∈I := by simpa using i 0 le_rfl

lemma ray.times (i : ray σ I) (k : ∀ j, 0<c j) (g : 0≤t) :
    σ*t ∈ Sampled.times I 0 c := by
  intro j
  rw [zero_add,mul_left_comm]
  exact i _ (mul_nonneg (k j).le g)

def series (σ b : ℝ) (p v q w : ℝ → Triple) :=
  ∀ j : Symbols,
    pair b (fun t => observe (relative (p (σ*t),v (σ*t))) (symbols j))
      (fun t => observe (relative (q (σ*t),w (σ*t))) (symbols j))

lemma series.reverse (a : series σ b p v q w) : series σ (-b) q w p v :=
  fun j => (a j).symm

theorem series.test (a : series σ b p v q w) (k : ∀ i, 0<c i) (P : Sampled.Poly n) :
    pair b (fun t => watch p v 0 c (σ*t) P) (fun t => watch q w 0 c (σ*t) P) := by
  unfold watch point
  apply letters
  rintro (_|⟨i,j⟩)
  · exact pair.time _ _
  simpa only [mark,Option.elim,readings,zero_add,mul_left_comm (c i) σ] using
    (a j).clock (k i)

end
end Three.EndShift

import FastSlidePowers

/-! Straight test directions at a physical state and at two translated observation times. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O U : Set E} {J : Set ℝ} {M : Submodule ℝ (ℝ → ℝ)}
variable {f g : ℝ × E → ℝ → ℝ} {x : E} {t : ℝ}
variable {A : PoleClock.Field E} {c u a d : ℝ} {z : ℝ × E}

def step (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) (r : ℝ) :=
  z + r • c • A.flow z

def course (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) (t u r : ℝ) : Twin E :=
  (step A c z r,t+r,u+r)

def carry (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) : Twin E :=
  (c • A.flow z,1,1)

def logRate (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) := -(c*z.1*A.a z)

theorem start (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) :
    step A c z 0 = z := by simp [step]

theorem step_zero (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) :
    HasDerivAt (step A c z) (c • A.flow z) 0 := by
  have h := ((hasDerivAt_id' (0:ℝ)).smul_const (c • A.flow z)).const_add z
  rw [one_smul] at h
  exact h

theorem course_zero (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) (t u : ℝ) :
    course A c z t u 0 = (z,t,u) := by simp [course,start]

theorem course_move (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) (t u : ℝ) :
    HasDerivAt (course A c z t u) (carry A c z) 0 :=
  (step_zero A c z).prodMk (((hasDerivAt_id' (0:ℝ)).const_add t).prodMk
    ((hasDerivAt_id' (0:ℝ)).const_add u))

theorem first_move (A : PoleClock.Field E) (c : ℝ) (z : ℝ × E) :
    HasDerivAt (fun s => (step A c z s).1)
      ((step A c z 0).1 * logRate A c z) 0 := by
  rw [start]
  have h := ((hasDerivAt_id' (0:ℝ)).mul_const (c*(A.flow z).1)).const_add z.1
  rw [one_mul] at h
  have h' : z.1 * logRate A c z = c*(A.flow z).1 := by
    simp only [logRate,PoleClock.Field.flow]
    ring
  rw [h']
  exact h

theorem move {F : Twin E → ℝ} (h : DifferentiableAt ℝ F (z,t,u)) :
    HasDerivAt (fun s => F (course A c z t u s))
      (fderiv ℝ F (z,t,u) (carry A c z)) 0 := by
  rw [←course_zero A c z t u] at h
  have d := h.hasFDerivAt.comp_hasDerivAt 0 (course_move A c z t u)
  rw [course_zero] at d
  exact d

def Drifts (A : PoleClock.Field E) (c d : ℝ) (z : ℝ × E) (J : Set ℝ)
    (f g : ℝ × E → ℝ → ℝ) :=
  ∀ t ∈ J, Rate (fun r => f (step A c z r) (t+r))
    (fun r => g (step A c z r) (t+r)) d 0

end
end Three.FastSlide

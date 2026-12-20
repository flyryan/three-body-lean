import TiltExcluded

/-! The squared cosine avoids orientation choices and denominators.
It is only an angle at noncollinear configurations. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

def constantTilt (S : Set Snapshot) (ℓ : V ℝ) (d : ℝ) : Prop :=
  ∀ r∈S, area r≠0 →
    (ℓ ⋆₃ area r)^2=d*(ℓ ⋆₃ ℓ)*(area r ⋆₃ area r)

def tiltPolynomial (ℓ : V ℝ) (d : ℝ) : Normals :=
  ((C ∘ ℓ) ⋆₃ X)^2-C (d*(ℓ ⋆₃ ℓ))*(X ⋆₃ X)

lemma tilt_eval (ℓ n : V ℝ) (d : ℝ) :
    eval n (tiltPolynomial ℓ d)=(ℓ ⋆₃ n)^2-d*(ℓ ⋆₃ ℓ)*(n ⋆₃ n) := by
  rw [tiltPolynomial,map_sub,map_pow,map_mul,eval_C,map_dot,map_dot,
    show eval n ∘ (C ∘ ℓ)=ℓ from funext fun _ => eval_C _,
    show eval n ∘ X=n from funext fun _ => eval_X _]

theorem constant_tilt_cost (s : S ⊆ m.shell h ℓ) (l : ℓ≠0)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    {d : ℝ} (k : d≠1) (b : constantTilt S ℓ d) :
    7≤(cartEquations S).height := by
  apply tilt_cost s l c u (F:=tiltPolynomial ℓ d)
  · rw [tilt_eval,show (ℓ ⋆₃ ℓ)^2-d*(ℓ ⋆₃ ℓ)*(ℓ ⋆₃ ℓ)=(1-d)*(ℓ ⋆₃ ℓ)^2 by ring]
    exact mul_ne_zero (sub_ne_zero.mpr k.symm) (pow_ne_zero _ (norm_positive l).ne')
  intro r i t
  rw [tilt_eval,dot_mul,mul_dot,dot_mul]
  by_cases a : area r=0
  · simp only [a,dot_zero,mul_zero];ring
  linear_combination t^2*b r i a

theorem tilt_parallel (m : Data) (h : ℝ) (l : ℓ≠0) :
    ∃ S ⊆ m.shell h ℓ, S.Nonempty ∧ m.Persists S ∧ m.algebraicOnEnergy h S ∧
      (cartEquations S).height=6 ∧ constantTilt S ℓ 1 := by
  obtain ⟨s,n,u,c,t⟩ := Frame.planar_real m h l
  refine ⟨_,s.1,n,u,c,t,?_⟩
  intro r k _
  obtain ⟨a,i⟩ := Restriction.parallel l k.2
  rw [i,dot_mul,mul_dot,dot_mul]
  ring

end
end Three.RealPhase.Data

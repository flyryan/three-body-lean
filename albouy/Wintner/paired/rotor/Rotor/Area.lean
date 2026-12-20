module

public import Rotor.Axis

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

def blade (e : Fin 4 ≃ ι) (d : V ℝ) (x : Four.Row ι ℝ) := d ⨯₃ edge e x
def pole (e : Fin 4 ≃ ι) (d : V ℝ) (x : Four.Row ι ℝ) := unit (blade e d x)
def area (e : Fin 4 ≃ ι) (d : V ℝ) (x y : Four.Row ι ℝ) : ℝ :=
  blade e d x ⬝ᵥ edge e y

lemma Axis.orthogonal (j : Axis e b d x) : Harbor.perpendicular (blade e d x) x := by
  have i : (blade e d x) ⬝ᵥ (x (e 1)-x (e 0))=0 := by
    rw [j.inner,dotProduct_smul,blade,dot_normal,smul_zero]
  have u : (blade e d x) ⬝ᵥ edge e x=0:=dot_normal' _ _
  have z (l : ι) : blade e d x ⬝ᵥ (x l-x (e 0))=0 := by
    obtain ⟨l,rfl⟩:=e.surjective l
    fin_cases l
    · simp
    · exact i
    · exact u
    · change blade e d x ⬝ᵥ (x (e 3)-x (e 0))=0
      rw [j.last]
      split <;>
        simp only [dotProduct_add,dotProduct_sub,i,u,dotProduct_smul,
          show blade e d x ⬝ᵥ d=0 from dot_normal d _,smul_zero,zero_add,sub_zero]
  intro l k
  rw [show x l-x k=x l-x (e 0)-(x k-x (e 0)) by abel,dotProduct_sub,z,z,sub_zero]

lemma Axis.pole (j : Axis e b d x) : Harbor.perpendicular (Rotor.pole e d x) x := by
  intro i k
  rw [Rotor.pole,unit,smul_dotProduct,j.orthogonal i k,smul_zero]

lemma edge_deriv (e : Fin 4 ≃ ι) (p : HasDerivAt q x t) :
    HasDerivAt (fun s=>edge e (q s)) (edge e x) t :=
  (hasDerivAt_pi.mp p (e 2)).sub (hasDerivAt_pi.mp p (e 0))

lemma blade_deriv (e : Fin 4 ≃ ι) (d : V ℝ) (p : HasDerivAt q x t) :
    HasDerivAt (fun s=>blade e d (q s)) (blade e d x) t := by
  have j:=cross_deriv (hasDerivAt_const t d) (edge_deriv e p)
  simpa only [blade,map_zero,LinearMap.zero_apply,zero_add] using j

variable [Fintype ι]
lemma area_deriv (p : Four.Physical M I q v) (tI : t∈I) (u : Axis e b d (q t)) :
    HasDerivAt (fun s=>area e d (q s) (v s)) 0 t := by
  have i:=Harbor.pairing (blade_deriv e d (p.first t tI)) (edge_deriv e (p.second t tI))
  have c : blade e d (q t) ⬝ᵥ edge e (Four.force M (q t))=0 := by
    rw [edge,dotProduct_sub,Harbor.on_force _ M u.orthogonal,Harbor.on_force _ M u.orthogonal,sub_zero]
  rw [c,add_zero,blade,dot_normal'] at i
  exact i

theorem area_const (p : Four.Physical M I q v) (u : ∀ t∈I, Axis e b d (q t))
    (sI : s∈I) (tI : t∈I) :
    area e d (q s) (v s) = area e d (q t) (v t) :=
  p.open_time.is_const_of_deriv_eq_zero (f:=fun s=>area e d (q s) (v s)) p.interval
    (fun t i=>(area_deriv p i (u t i)).differentiableAt.differentiableWithinAt)
    (fun t i=>(area_deriv p i (u t i)).deriv) sI tI

end Rotor

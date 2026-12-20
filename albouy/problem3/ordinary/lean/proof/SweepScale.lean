import SweepGradient

/-! Differentiating the scaling of a real normal, and reading that
identity back at the generic point of the physical family. -/
namespace Three.RealPhase.Data.Directions
noncomputable section
open MvPolynomial Restriction Filter Topology

lemma slope (a : V ℝ) (t : ℝ) (f : Normals) :
    HasDerivAt (fun u : ℝ => eval (u • a) f) (a ⋆₃ (eval (t • a) ∘ grad f)) t := by
  let w (p : Normals) := deriv (fun u : ℝ => eval (u • a) p) t
  have d (p : Normals) : DifferentiableAt ℝ (fun u : ℝ => eval (u • a) p) t := by
    induction p using MvPolynomial.induction_on with
    | C r => simp only [eval_C];fun_prop
    | add x y i j => simp only [map_add];exact i.add j
    | mul_X p i q =>
      simp only [map_mul,eval_X,Pi.smul_apply,smul_eq_mul]
      exact q.mul (by fun_prop)
  have g (p) : HasDerivAt (fun u : ℝ => eval (u • a) p) (w p) t := (d p).hasDerivAt
  have e : Rule (eval (t • a)) w := by
    constructor <;> intro p q
    · apply (g _).unique
      simp only [map_add]
      exact (g p).add (g q)
    · apply (g _).unique
      simp only [map_mul]
      exact (g p).mul (g q)
  have c (r) : w (C r)=0 := by simp [w]
  have x : w ∘ X=a := by
    funext i
    apply (g _).unique
    simp only [eval_X,Pi.smul_apply,smul_eq_mul]
    simpa using (hasDerivAt_id' t).mul_const (a i)
  have q := chain e c f
  rw [x] at q
  rw [←q];exact g _

lemma slope_zero {a : V ℝ} {t} (z : (t:ℝ)≠0) {f : Normals}
    (u : ∀ b : ℝ, b≠0 → eval (b • a) f=0) :
    a ⋆₃ (eval (t • a) ∘ grad f)=0 := by
  have ev : (fun r : ℝ => eval (r • a) f) =ᶠ[𝓝 t] (fun _ => (0:ℝ)) :=
    (continuousAt_id.eventually_ne z).mono fun _ k => u _ k
  exact (slope a t f).unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ev)

def scaled (t : ℝ) : Normals →+* Phase :=
  eval₂Hom sc (sc t • normalXY)
def cone (S : Set Snapshot) : Set Normals :=
  {f | ∀ t : ℝ, t≠0 → scaled t f∈equationsOf S}

variable {m : Data} {S : Set Snapshot} {r : Snapshot} {f : Normals} {t : ℝ}

lemma reading (v : m.Valid r) (t : ℝ) :
    (observe (relative r)).comp (scaled t)=eval (t • area r) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply,scaled,eval₂Hom_C,read_scalar v,eval_C]
  · intro i
    rw [RingHom.comp_apply,scaled,eval₂Hom_X',eval_X,Pi.smul_apply,smul_eq_mul,
      map_mul,read_scalar v,Pi.smul_apply,smul_eq_mul,←read_area v]
    rfl

lemma at_point (v : m.Valid r) (i : r∈S) (u : f∈cone S) (w : t≠0) :
    eval (t • area r) f=0 := by
  rw [←reading v]
  exact u t w _ (Set.mem_image_of_mem _ i)

lemma radial (v : ∀ r∈S, m.Valid r) (u : f∈cone S) (w : t≠0) :
    normalXY ⋆₃ (scaled t ∘ grad f)∈equationsOf S := by
  rintro _ ⟨r,k,rfl⟩
  rw [map_dot,read_area (v _ k),←Function.comp_assoc]
  change area r ⋆₃ (((observe (relative r)).comp (scaled t)) ∘ grad f)=0
  rw [reading (v _ k)]
  exact slope_zero w (fun _ z => at_point (v _ k) k u z)

lemma available (v : ∀ r∈S, m.Valid r) (n : S.Nonempty) (b : planeRelation S) :
    ∃ f∈cone S, ∃ t : ℝ, t≠0 ∧ ∃ i, scaled t (grad f i)∉equationsOf S := by
  obtain ⟨r,k⟩ := n
  have c (a) (e : C a∈cone S) : a=0 := by
    have d := at_point (v _ k) k e one_ne_zero
    rwa [eval_C] at d
  obtain ⟨F,⟨x,y,g⟩,l⟩ := b
  have j : F∈cone S := by
    rintro t _ _ ⟨q,p,rfl⟩
    rw [←RingHom.comp_apply,reading (v _ p)]
    exact l q p t
  obtain ⟨f,u,i,w⟩ := regular_eq _ c ⟨F,j,fun a => g (by rw [a,map_zero])⟩
  by_contra! bad
  exact w (fun t z => bad f u t z i)

end
end Three.RealPhase.Data.Directions

module

public import Rotor.Basis

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- Both rows of a symmetric phase point satisfy these two relations. -/
structure Axis (e : Fin 4 ≃ ι) (b : Bool) (d : V ℝ) (x : Four.Row ι ℝ) : Prop where
  inner : x (e 1)-x (e 0) = ((x (e 1)-x (e 0)) ⬝ᵥ d) • d
  last : x (e 3)-x (e 0) =
    if b then (x (e 1)-x (e 0)) + edge e x - (2 * (edge e x ⬝ᵥ d)) • d
    else (2 * (edge e x ⬝ᵥ d)) • d - edge e x

lemma Frame.line (g : Frame e b r a w d f n) {L : V ℝ} (l : L ⬝ᵥ L=1)
    (j : r (e 3)-r (e 0)=move L b (edge e r)) :
    ∀ x : V ℝ, (x ⬝ᵥ d) • d = (x ⬝ᵥ L) • L := by
  have m : (2*a) • d = (2 * (edge e r ⬝ᵥ L)) • L := by
    rw [←g.bisectors.1,j]
    cases b <;> simp only [move,mirror,l,div_one,Bool.false_eq_true,ite_false,ite_true,edge] <;> abel
  let u := (2*a)⁻¹ * (2 * (edge e r ⬝ᵥ L))
  have p : d = u • L := by
    rw [show u=(2*a)⁻¹ * (2 * (edge e r ⬝ᵥ L)) from rfl,← smul_smul,←m]
    exact (inv_smul_smul₀ (mul_ne_zero two_ne_zero g.axial.ne') d).symm
  have v := g.basis.en
  rw [p,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,l,mul_one] at v
  intro x
  rw [p,dotProduct_smul,smul_eq_mul,smul_smul,mul_right_comm,v,one_mul]

lemma on_axis {σ : Equiv.Perm ι} {L : V ℝ}
    (c : σ (e 2)=e 3) (i : σ (e 3)=e 2)
    (j : σ (e 0)=if b then e 1 else e 0) (k : σ (e 1)=if b then e 0 else e 1)
    (l : L ⬝ᵥ L=1) (u : ∀ x : V ℝ, (x ⬝ᵥ d) • d = (x ⬝ᵥ L) • L)
    (y : Four.Linked σ L b x) : Axis e b d x := by
  have e₀ := (reverse_edge l e c i j k y).1
  have t:=y (e 3) (e 0)
  rw [i,j] at t
  constructor
  · rw [u]
    exact e₀
  · rw [t,mul_smul,u]
    cases b
    · simp only [Bool.false_eq_true,ite_false,move,mirror,l,div_one,edge,neg_sub,mul_smul]
    · simp only [ite_true,move,mirror,l,div_one,edge]
      rw [show x (e 2)-x (e 1)=x (e 2)-x (e 0)-(x (e 1)-x (e 0)) by abel,
        sub_dotProduct,mul_sub,sub_smul,mul_smul,mul_smul,←e₀,two_smul,two_smul]
      abel

lemma Frame.axis (g : Frame e b r a w d f n) (u : Mode m e b I q v)
    (i : ∀ᶠ t in atTop,t∈I) (l : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 r)) :
    ∀ t∈I,Axis e b d (q t) ∧ Axis e b d (v t) := by
  obtain ⟨σ,L,_,_,h,j,k,z,p,f⟩:=u.action
  have a:=limit_image l (i.mono fun t b=>(f t b).1) (e 3) (e 0)
  rw [j,k,apply_ite r,g.same,ite_self] at a
  have y:=g.line p a
  intro t m
  exact ⟨on_axis h j k z p y (f t m).1,on_axis h j k z p y (f t m).2⟩

end Rotor

import OrbitDenseDifferential

/-! A rotation saturation theorem and a finite-velocity criterion on real families. -/
namespace Three.OrbitDense
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial _root_.Three.OrbitTest
variable {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {p f : R} {Q W : Point} {a b c d k : ℝ}


def Dense (S : Set Snapshot) :=
  ∀ p : R, (∀ r∈S, Vanishes r.1.pair p) → p=0

variable (s : S ⊆ m.shell h ℓ) (u : (cartEquations S).IsPrime)
    (v : m.Persists S) (j : ∃ r∈S, area r≠0) (b₀ : ¬m.isosceles S)
include s u v j b₀

theorem dense (z : (cartEquations S).height=(positionEquations S).height+5) : Dense S := by
  intro p y
  by_contra n
  obtain ⟨k,_,e⟩ := OrbitTest.test s u v j b₀ z n
  exact e (fun r l => (y r l).iterate k)

theorem classify (i : ¬Dense S) :
    (ℓ=0 ∧ planeRelation S) ∨ onePlane S ∨
    ((cartEquations S).height=(positionEquations S).height+6 ∧
      algebraicRates S ∧ finiteRates S) := by
  rcases rate_trichotomy s u v j with ⟨_,⟨z,_⟩|⟨_,a,c⟩|⟨_,h,_⟩⟩|⟨e,_⟩|k
  · exfalso
    apply i
    intro p y
    have x : p∈positionEquations S := fun r l => start (y r l)
    have := Tilt.pos_prime s u
    rw [Ideal.height_eq_zero_iff_eq_bot.mp z,Ideal.mem_bot] at x
    exact x
  · exact Or.inl ⟨a,c⟩
  · exact Or.inr (Or.inl h)
  · exact (i (dense s u v j b₀ e)).elim
  exact Or.inr (Or.inr k)

theorem finite (l : ℓ≠0) (e : ¬onePlane S) (p₀ : p≠0)
    (r₀ : ∀ r∈S, Vanishes r.1.pair p) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
    algebraicRates S ∧ finiteRates S := by
  have i := classify s u v j b₀ (fun k => p₀ (k p r₀))
  exact (i.resolve_left (fun y => l y.1)).resolve_left e

open MvPolynomial
abbrev Observable := MvPolynomial (Edge ⊕ Fin 3) ℝ

omit s u v j b₀ in
def data {A : Type} [CommRing A] (W : Idx → A) : Edge ⊕ Fin 3 → A :=
  Sum.elim (fun i => B i W ⋆₃ B i W) (Ruler.x W ×₃ Ruler.y W)

omit s u v j b₀ in
def pull (f : Observable) : R := eval₂Hom MvPolynomial.C (data MvPolynomial.X) f

omit s u v j b₀ in
lemma observe (Q : Point) (f : Observable) :
    eval Q (pull f)=eval (data Q) f := by
  have a (i : Edge ⊕ Fin 3) : eval Q (data (MvPolynomial.X : Idx → R) i)=data Q i := by
    rcases i with i|i
    · change eval Q (B i MvPolynomial.X ⋆₃ B i MvPolynomial.X)=_
      have e : eval Q ∘ B i MvPolynomial.X=B i Q := by
        rw [show eval Q ∘ B i MvPolynomial.X=B i (eval Q ∘ MvPolynomial.X)
          from Axial.hom (eval Q) i false MvPolynomial.X,
          show eval Q ∘ (MvPolynomial.X : Idx → R)=Q from funext eval_X]
      rw [map_dot,e]
      rfl
    change (eval Q ∘ (Xd ×₃ Yd)) i=_
    have c : eval Q ∘ Xd=Ruler.x Q := funext fun _ => eval_X _
    have d : eval Q ∘ Yd=Ruler.y Q := funext fun _ => eval_X _
    rw [map_cross,c,d]
    rfl
  induction f using MvPolynomial.induction_on with
  | C x => rw [pull,eval₂Hom_C,eval_C,eval_C]
  | add f g p q =>
    unfold pull at *
    rw [map_add,map_add,p,q,map_add]
  | mul_X f i p =>
    unfold pull at *
    rw [map_mul,map_mul,p,eval₂Hom_X',a,map_mul,eval_X]

omit s u v j b₀ in
lemma observe_angle (e : Angle Q a b) : data (rotate Q a b)=data Q := by
  funext i
  rcases i with i|i
  · exact side e i
  exact congrFun (same_axis e) i

theorem observations (z : (cartEquations S).height=(positionEquations S).height+5)
    (f : Observable) (e : ∀ r∈S, eval (data r.1.pair) f=0) :
    ∀ Q : Point, eval (data Q) f=0 := by
  have a : pull f=0 := by
    apply dense s u v j b₀ z
    intro r i a b t
    rw [observe,observe_angle t,e r i]
  intro Q
  rw [←observe,a,map_zero]

theorem finite_from_data (l : ℓ≠0) (e : ¬onePlane S) (f : Observable)
    (valid : ∀ r∈S, eval (data r.1.pair) f=0)
    (nontrivial : ∃ Q : Point, eval (data Q) f≠0) :
    (cartEquations S).height=(positionEquations S).height+6 ∧
    algebraicRates S ∧ finiteRates S := by
  obtain ⟨Q,k⟩ := nontrivial
  have a : pull f≠0 := fun z => k (by rw [←observe,z,map_zero])
  apply finite s u v j b₀ l e a
  intro r i a b t
  rw [observe,observe_angle t,valid r i]

end
end Three.OrbitDense

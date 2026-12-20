import LowerHeight

/-! Generators and relations of the whole phase ring. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial

def sc : ℝ →+* Phase := C.comp (pos.comp C)
def position (i : Idx) : Phase := C (Q i)
def velocity (i : Idx) : Phase := X i
def rootVar (e : Edge) : Phase := C (ρ e)
def invVar (e : Edge) : Phase := C (recip e)
lemma inverses (e) : rootVar e * invVar e = 1 := by
  rw [rootVar,invVar,←map_mul,ρ_recip,map_one]
lemma root_unit (e) : IsUnit (rootVar e) :=
  (lengthUnit e).isUnit.map (C : domain →+* Phase)

def sides {R : Type} [CommRing R] (q : Idx → R) : Edge → V R
  | .x => q ∘ Sum.inl
  | .y => q ∘ Sum.inr
  | .z => (q ∘ Sum.inl)+(q ∘ Sum.inr)

lemma position_edge (e) : sides position e=edgeP e := by
  cases e
  · rfl
  · rfl
  · funext i
    change position (Sum.inl i)+position (Sum.inr i)=
      (C (pos ((left ℝ) i+(right ℝ) i)) : Phase)
    rw [map_add,map_add];rfl
lemma speed_edge (e) : sides velocity e=edgeV e := by cases e <;> rfl
lemma root_square (e) : rootVar e*rootVar e=edgeP e ⋆₃ edgeP e := by
  rw [rootVar,←map_mul,ρ_pair,square,map_dot,map_dot];rfl

lemma whole {B : Subring Phase}
    (c : ∀ a, sc a∈B) (x : ∀ i, position i∈B) (w : ∀ i, velocity i∈B)
    (l : ∀ e, rootVar e∈B) (r : ∀ e, invVar e∈B) : ∀ p, p∈B := by
  have cp (p) : C (pos p)∈B := by
    induction p using MvPolynomial.induction_on with
    | C a => exact c a
    | add p q hp hq => rw [map_add,map_add];exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact B.mul_mem hp (x i)
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact induction_domain (B:=B.comap C) cp l r a
  | add p q hp hq => exact B.add_mem hp hq
  | mul_X p i hp => exact B.mul_mem hp (w i)

variable {T : Type} [CommRing T]
lemma whole_ext {f g : Phase →+* T} (a : ∀ b, f (sc b)=g (sc b))
    (q : ∀ i, f (position i)=g (position i)) (u : ∀ i, f (velocity i)=g (velocity i))
    (l : ∀ e, f (rootVar e)=g (rootVar e)) : f=g := by
  have v (e) : f (invVar e)=g (invVar e) := by
    apply ((root_unit e).map f).mul_left_cancel
    rw [←map_mul,inverses,map_one,l,←map_mul,inverses,map_one]
  exact DFunLike.ext _ _ (whole (B:=f.eqLocus g) a q u l v)

lemma lengths_eval (c : ℝ →+* T) (q : Idx → T) (e) :
    eval₂Hom c q (square e)=sides q e ⋆₃ sides q e := by
  rw [square,map_dot]
  have eq : eval₂Hom c q ∘ coords e=sides q e := by
    cases e <;> funext i <;> simp [coords,sides,left,right]
  rw [eq]

theorem extend (c : ℝ →+* T) (q v : Idx → T) (l : Edge → T) (u : ∀ e, IsUnit (l e))
    (s : ∀ e, l e*l e=sides q e ⋆₃ sides q e) :
    ∃ f : Phase →+* T, (∀ b, f (sc b)=c b) ∧ (∀ i, f (position i)=q i) ∧
      (∀ i, f (velocity i)=v i) ∧ ∀ e, f (rootVar e)=l e := by
  let π := eval₂Hom c q
  let d (e) := (u e).unit
  have sq (e) : (d e:T)*(d e:T)=π (square e) := (s e).trans (lengths_eval c q e).symm
  obtain ⟨ψ,⟨b,k⟩,_⟩ := universal π d sq
  refine ⟨eval₂Hom ψ v,?_,?_,fun i => eval₂Hom_X' _ _ _,?_⟩
  · intro r
    exact (eval₂Hom_C _ _ _).trans ((b _).trans (eval₂Hom_C _ _ _))
  · intro i
    exact (eval₂Hom_C _ _ _).trans ((b _).trans (eval₂Hom_X' _ _ _))
  · intro e
    exact (eval₂Hom_C _ _ _).trans (k e)

#print axioms extend
end
end Three.RealPhase

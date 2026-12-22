import NormalMotionWitness

/-! A choice of parameter recovers the same gradient after any invertible in-plane change. -/
namespace Three.NormalMotion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {F Z D : E → E}
open RealPhase.Fibre
open MvPolynomial Directions RealPhase.Data.Frame
variable {f : Normals} {t : ℝ} {x y z l : V ℝ}


lemma transport (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (v : f∈Directions.cone S)
    (w : t≠0) (h₁ : Restriction.All (Projective.cone S)) (j : r∈S)
    {a b c d : ℝ} (p : x=a • (r.1.b-r.1.a)+b • (r.1.c-r.1.b))
    (q : y=c • (r.1.b-r.1.a)+d • (r.1.c-r.1.b)) (k : a*d-b*c≠0) :
    (eval (t • area r) ∘ grad f) ×₃ turn (α m) (β m) (γ m) ℓ x y=0 := by
  have z := freedom s u v (div_ne_zero w k) h₁ j p q
  have i : x ×₃ y=(a*d-b*c) • area r := by rw [p,q,mix_cross];rfl
  rw [i,smul_smul,div_mul_cancel₀ _ k] at z
  exact z

lemma aim (s : S ⊆ m.shell h ℓ) (u : m.Persists S) (v : f∈Directions.cone S)
    (w : t≠0) (h₁ : Restriction.All (Projective.cone S)) (j : r∈S)
    (e : area r≠0) (g : eval (t • area r) ∘ grad f≠0) :
    ℓ ⋆₃ (r.1.b-r.1.a)=0 ∧ ℓ ⋆₃ (r.1.c-r.1.b)=0 := by
  let x := r.1.b-r.1.a
  let y := r.1.c-r.1.b
  let a := ℓ ⋆₃ x
  let b := ℓ ⋆₃ y
  let z := a • x+b • y
  let k := b • x+(-a) • y
  by_contra n
  have h : a*a+b*b≠0 := by
    intro i
    apply n
    change a=0 ∧ b=0
    constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]
  have l : a*(-a)-b*b≠0 := fun p => h (by linarith)
  have l' : (a+b)*(-a)-(b+ -a)*b≠0 := fun p => l (by linarith)
  have i : z ×₃ k≠0 := by
    rw [show z=a • x+b • y from rfl,show k=b • x+(-a) • y from rfl,mix_cross]
    exact smul_ne_zero l e
  have o : ℓ ⋆₃ z≠0 := by rw [show z=a • x+b • y from rfl,dot_add,dot_mul,dot_mul]; exact h
  have b₀ : ℓ ⋆₃ k=0 := by
    dsimp only [k,a,b]
    rw [dot_add,dot_mul,dot_mul]
    ring
  have m' : z+k=(a+b) • x+(b+ -a) • y := by dsimp only [z,k];rw [add_smul,add_smul];abel
  apply g
  exact both (transport s u v w h₁ j (x:=z) (y:=k) rfl rfl l)
    (transport s u v w h₁ j (x:=z+k) (y:=k) m' rfl l')
    (independent i o b₀ (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)).ne')

end
end Three.NormalMotion

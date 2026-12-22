import IsoAxesFinal

/-! Cartesian axes at the generic point of an isosceles family. -/
namespace Three.IsoSample
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Axial
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


abbrev pos (φ : Phase →+* E) (t : Edge) (j : Bool) := axis t j (φ ∘ position)
abbrev rate (φ : Phase →+* E) (t : Edge) (j : Bool) := axis t j (φ ∘ velocity)
abbrev base (φ : Phase →+* E) (t : Edge) := φ (rootVar t)
abbrev side (φ : Phase →+* E) (t : Edge) := φ (rootVar (Axial.left t))

lemma size (φ : Phase →+* E) (t) :
    pos φ t false ⋆₃ pos φ t false = base φ t ^ 2 := by
  rw [sq]
  exact (Place.base2 φ t).symm

lemma parallelogram (q : Idx → E) (t : Edge) :
    Axial.H t q ⋆₃ Axial.H t q + B t q ⋆₃ B t q =
      2*((B (Axial.left t) q ⋆₃ B (Axial.left t) q)+(B (Axial.right t) q ⋆₃ B (Axial.right t) q)) := by
  cases t <;> simp only [Axial.H,B,Axial.left,Axial.right,sides,sub_dot,dot_sub,add_dot,dot_add,
    dot_comm (q ∘ Sum.inr) (q ∘ Sum.inl)] <;> ring

variable (w : Ruler.At m h 0 S φ) (a : Match m t S)
include w a

lemma other : φ (rootVar (Axial.right t))=side φ t := by
  rw [side,←sub_eq_zero,←map_sub,w.vanishes]
  rintro _ ⟨r,k,rfl⟩
  rw [map_sub,Jacobi.root_value (w.valid r k),Jacobi.root_value (w.valid r k),a.dist r k,sub_self]

lemma span : pos φ t true ⋆₃ pos φ t true = IsoPair.width (base φ t) (side φ t) := by
  have s:=parallelogram (φ ∘ position) t
  rw [←Place.base2,←Place.base2,←Place.base2,other w a] at s
  change Axial.H t (φ ∘ position) ⋆₃ Axial.H t (φ ∘ position) = 4*side φ t^2-base φ t^2
  unfold base side at *
  linear_combination s

end
end Three.IsoSample

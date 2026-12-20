import JacobiOrdered

/-! Transfer of positive lengths, noncollinearity, and polynomial length
relations at the generic point. Exceptional real states are allowed. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {h : ℝ} {S : Set Snapshot} {φ : Phase →+* E}

open RealPhase.Data RealPhase.Data.Restriction

lemma root_value {r : Snapshot} (v : m.Valid r) (e) :
    observe (relative r) (rootVar e)=dist r.1.pair e := by
  have a : observe (relative r)=atState (r.1.admissible.mpr v.1) r.2.pair := sample_eq _ _
  rw [a,rootVar,at_C,value_ρ]

lemma pos_root (v : ∀ r∈S, m.Valid r) (e) :
    ∀ x∈relative '' S, 0<observe x (rootVar e) := by
  rintro _ ⟨r,k,rfl⟩
  rw [root_value (v r k)]
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (r.1.admissible.mpr (v r k).1 e).symm

lemma triangle (v : ∀ r∈S, m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (t : ∃ r∈S, area r≠0) : Fibre.first φ ×₃ Fibre.second φ≠0 := by
  obtain ⟨r,i,h⟩ := t
  intro b
  have c : φ ∘ normalXY=0 := by rw [normalXY,map_cross];exact b
  apply h
  rw [←read_area (v _ i)]
  funext j
  have e : normalXY j∈equationsOf S := by rw [←k];exact RingHom.mem_ker.mpr (congrFun c j)
  exact e _ (Set.mem_image_of_mem relative i)

def index : Edge → I
  | .x => 0
  | .y => 1
  | .z => 2

lemma index_left : Function.LeftInverse Mix.edge index := by intro i;cases i <;> rfl

lemma side_image (φ : Phase →+* E) (f : SidePoly) :
    φ (sideMap f)=MvPolynomial.eval₂Hom (scalar φ) (φ ∘ rootVar) f := by
  unfold sideMap
  induction f using MvPolynomial.induction_on with
  | C t => rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_C];rfl
  | add p q a b => rw [map_add,map_add,map_add,a,b]
  | mul_X p i u => rw [map_mul,map_mul,map_mul,MvPolynomial.eval₂Hom_X',
      MvPolynomial.eval₂Hom_X',u];rfl

lemma lengths (v : ∀ r∈S, m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (t : Shape.lengths S) : Dependent (scalar φ) (radius φ) := by
  obtain ⟨f,n,b⟩ := t
  have q : sideMap f∈equationsOf S := by
    rintro _ ⟨r,i,rfl⟩
    rw [read_sides (v r i),b r i]
  have e : radius φ ∘ index=φ ∘ rootVar := by funext j;cases j <;> rfl
  refine ⟨MvPolynomial.rename index f,
    (map_ne_zero_iff _ (MvPolynomial.rename_injective index index_left.injective)).mpr n,?_⟩
  rw [MvPolynomial.eval₂Hom_rename,e,←side_image,←RingHom.mem_ker,k]
  exact q

end
end Three.Jacobi

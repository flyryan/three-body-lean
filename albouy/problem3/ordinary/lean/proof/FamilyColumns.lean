import FamilyDimension

/-! The action of the spatial spin on ordinary position polynomials.
The argument never divides by the instantaneous area. -/
namespace Three.RealPhase.Data.Family.Pos
noncomputable section
open Restriction MvPolynomial Symmetry

def cols : Set (V R) := {Xd,Yd}
def turn (ω : V ℝ) : R → R :=
  derivVec (pack ((C ∘ ω) ×₃ Xd) ((C ∘ ω) ×₃ Yd))

lemma law (ω : V ℝ) : Law (turn ω) := deriv_law _
lemma const (ω : V ℝ) (r) : turn ω (C r)=0 := derivVec_C _ _
lemma turns (ω : V ℝ) {z : V R} (k : z∈cols) : turn ω ∘ z=(C ∘ ω) ×₃ z := by
  rcases k with rfl|h
  · exact funext fun i => derivVec_X _ (Sum.inl i)
  rw [Set.mem_singleton_iff] at h
  subst z
  exact funext fun i => derivVec_X _ (Sum.inr i)

lemma determines {E : Type} [CommRing E] {φ : R →+* E} {Z : R → E}
    (d : Rule φ Z) (b : ∀ a, Z (C a)=0) (x : ∀ p∈cols, Z ∘ p=0) :
    ∀ f, Z f=0 := by
  have k (i : Idx) : Z (X i)=0 := by
    cases i with
    | inl j => exact congrFun (x Xd (by simp [cols])) j
    | inr j => exact congrFun (x Yd (by simp [cols])) j
  intro f
  induction f using MvPolynomial.induction_on with
  | C r => exact b r
  | add p q u v => rw [d.add,u,v,add_zero]
  | mul_X p i u => rw [d.mul,u,k,zero_mul,mul_zero,add_zero]

variable {ω : V ℝ} {D : Phase → Phase} {m : Data}

lemma equivariant (a : m.Spin ω D) (f : R) : D (embedQ f)=embedQ (turn ω f) := by
  have column {z} (k : z∈cols) : D ∘ (embedQ ∘ z)=embedQ ∘ (turn ω ∘ z) := by
    have h : embedQ ∘ z∈columns := by
      simp only [cols,Set.mem_insert_iff,Set.mem_singleton_iff] at k
      rcases k with rfl|rfl
      · exact show Xcol∈columns from by simp [columns,Xcol]
      · exact show Ycol∈columns from by simp [columns,Ycol]
    rw [turns ω k,map_cross,a.turns _ h]
    rfl
  have x (i : Idx) : D (embedQ (X i))=embedQ (turn ω (X i)) := by
    cases i with
    | inl j => exact congrFun (column (z:=Xd) (by simp [cols])) j
    | inr j => exact congrFun (column (z:=Yd) (by simp [cols])) j
  induction f using MvPolynomial.induction_on with
  | C r => rw [Restriction.embed_c,a.const,const,map_zero]
  | add p q u v => rw [map_add,a.change.law.add,(law ω).add,map_add,u,v]
  | mul_X p i u => rw [map_mul,prodD a.change.law,prodD (law ω),u,x,map_add,map_mul,map_mul]

lemma projected (a : m.Spin ω D) (P : Ideal Phase) :
    projection (core a.change.law P)=core (law ω) (projection P) := by
  have e (n : ℕ) (f : R) : D^[n] (embedQ f)=embedQ ((turn ω)^[n] f) := by
    induction n with
    | zero => rfl
    | succ n i => rw [Function.iterate_succ_apply',i,equivariant a,Function.iterate_succ_apply']
  ext f
  exact forall_congr' fun n => show D^[n] (embedQ f)∈P ↔ embedQ ((turn ω)^[n] f)∈P by rw [e]

end
end Three.RealPhase.Data.Family.Pos

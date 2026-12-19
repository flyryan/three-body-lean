import AxialDepend

/-! An instantaneous test in ordinary Cartesian coordinates. Each velocity
must annihilate the gradient of every position identity. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {t : Edge} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E}

open MvPolynomial

def linear (f : R) (r : Snapshot) :=
  ∑ i, eval r.1.pair (pderiv i f)*r.2.pair i

def tangent (S : Set Snapshot) :=
  ∀ f∈positionEquations S, ∀ r∈S, linear f r=0

lemma read_linear (v : m.Valid r) (f : R) :
    observe (relative r) (m.derivative (embedQ f))=linear f r := by
  change observe (relative r) (m.derivative (C (pos f)))=_
  rw [m.derivative_position,lin,map_sum,linear]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  exact congrArg₂ (·*·) (applyQ v _) (congrFun (read_v v) i)

lemma tangent_iff (v : ∀ r∈S, m.Valid r) :
    tangent S ↔ ∀ f, embedQ f∈equationsOf S → m.derivative (embedQ f)∈equationsOf S := by
  rw [tangent,Tilt.proj_eq v]
  refine ⟨?_,?_⟩
  · rintro l f i _ ⟨r,j,rfl⟩
    rw [read_linear (v r j)]
    exact l f i r j
  intro l f i r j
  rw [←read_linear (v r j)]
  exact l f i _ (Set.mem_image_of_mem relative j)

lemma first_order (v : ∀ r∈S, m.Valid r) (u : m.Persists S) : tangent S :=
  (tangent_iff v).mpr fun _ => invariant_set v u _

theorem extend [CharZero E] (v : ∀ r∈S, m.Valid r) (k : RingHom.ker φ=equationsOf S)
    (n : tangent S) : ∃ F : E → E, Law F ∧ (∀ r, F (φ (sc r))=0) ∧
      ∀ i, F (φ (position i))=φ (velocity i) := by
  have d := (m.law.post φ).pre embedQ
  have a : ∀ f, (φ.comp embedQ) f=0 → (φ ∘ m.derivative ∘ embedQ) f=0 := by
    intro f h
    change φ (embedQ f)=0 at h
    change φ (m.derivative (embedQ f))=0
    rw [←RingHom.mem_ker,k] at h ⊢
    exact (tangent_iff v).mp n f h
  obtain ⟨F,g,b⟩ := (descend d a).total
  have r (f) : F (φ (embedQ f))=φ (m.derivative (embedQ f)) := b _ _ ⟨f,rfl,rfl⟩
  exact ⟨F,g,fun x => (r (C x)).trans (by
    change φ (m.derivative (sc x))=0
    rw [m.dsc,map_zero]),
    fun i => (r (X i)).trans (congrArg φ (m.Dq i))⟩

end
end Three.Axial

module

public import ThreeBody.SpatialFormula

/-! # Exact equivalence between a physical time and a finite position certificate -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

variable {X : Triple3} {i : Choices} {ε : ℝ} {l r : ℚ} {N : ℕ}

variable {a : ℕ → Sphere}

namespace Formula
variable (H : Formula M X V a f)
include H

lemma valid (C : Certificate a T ε l r N) :
    T ∈ events a ∧ ‖f T - approximation M X V T a l r N‖ < ε := by
  obtain ⟨u,hu,rfl⟩ := C.attains H.disk
  refine ⟨⟨u,abs_lt.mp hu,rfl⟩,?_⟩
  rw [←H.position u hu,readPosition,approximation,restore_sub]
  exact C.sound H.disk M hu rfl

theorem attainable (hε : 0 < ε) :
    T ∈ events a ↔ ∃ l r : ℚ, ∃ N, Certificate a T ε l r N := by
  constructor
  · intro ht
    obtain ⟨u,⟨hu,ht⟩,_⟩ := H.at_time ht
    exact H.disk.complete hu ht hε
  rintro ⟨l,r,N,C⟩
  exact (H.valid C).1

theorem eventual (ht : T ∈ events a) (hε : 0 < ε) :
    ∃ l r : ℚ, ∀ᶠ N in atTop, Certificate a T ε l r N ∧
      ‖f T - approximation M X V T a l r N‖ < ε := by
  obtain ⟨u,⟨hu,h⟩,_⟩ := H.at_time ht
  obtain ⟨l,r,_,_,h'⟩ := H.disk.eventually_certified hu h hε
  exact ⟨l,r,h'.mono fun _ C => ⟨C,(H.valid C).2⟩⟩

end Formula

namespace MaximalFlight
variable (H : MaximalFlight M X V D f)
include H

theorem certifies (hi : Covers i X) (C : Certificate (expansion M X V i) T ε l r N) :
    T ∈ D ∧ ‖f T - approximation M X V T (expansion M X V i) l r N‖ < ε := by
  obtain ⟨g,G⟩ := hi.formula M V
  have hh := H.unique G.maximal
  have hc := G.valid C
  have ht := hh.1.symm ▸ hc.1
  rw [hh.2 ht]
  exact ⟨ht,hc.2⟩

theorem certificate_iff (hi : Covers i X) (hε : 0 < ε) :
    T ∈ D ↔ ∃ l r : ℚ, ∃ N, Certificate (expansion M X V i) T ε l r N := by
  obtain ⟨_,G⟩ := hi.formula M V
  rw [(H.unique G.maximal).1]
  exact G.attainable hε

theorem predict (hi : Covers i X) (ht : T ∈ D) (hε : 0 < ε) :
    ∃ l r : ℚ, ∃ N, Certificate (expansion M X V i) T ε l r N ∧
      ‖f T - approximation M X V T (expansion M X V i) l r N‖ < ε := by
  obtain ⟨l,r,N,C⟩ := (H.certificate_iff hi hε).mp ht
  exact ⟨l,r,N,C,(H.certifies hi C).2⟩

end MaximalFlight

/-- No additional promise on the target time is needed when angular momentum
is nonzero. This includes the instants of binary collision. -/
theorem arbitrary_time (M : Masses) (X V : Triple3) (h : Sundman.ordinary X)
    (hspin : ∃ x y, M.angular X V x y ≠ 0) :
    ∃ f, MaximalFlight M X V univ f ∧ ∀ T ε : ℝ, 0 < ε →
      ∃ l r : ℚ, ∃ N, Certificate (expansion M X V (preferred X)) T ε l r N ∧
        ‖f T - approximation M X V T (expansion M X V (preferred X)) l r N‖ < ε := by
  obtain ⟨D,f,A⟩ := spatial M X V h
  obtain ⟨x,y,hxy⟩ := hspin
  have he := A.all x y hxy
  subst D
  exact ⟨f,A,fun T _ hε => A.predict (preferred_covers h) (mem_univ T) hε⟩

end ThreeBody.Space

import StretchLocks

/-! The algebraic trace of the positions is a whole two-dimensional linear space on a single orbit. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
variable {w : Bool → V ℝ}

def spanOf (t : Edge) (w : Bool → V ℝ) (a b : ℝ) :=
  arrange t (a • w false) (b • w true)

def fills (t : Edge) (w : Bool → V ℝ) (S : Set Snapshot) :=
  ∀ f∈positionEquations S, ∀ a b : ℝ, eval (spanOf t w a b) f=0

lemma pinned.rows (z : pinned t w S) (j i l) :
    axisLin t j (w j) i l∈positionEquations S := by
  intro x e
  obtain ⟨a,k⟩ := z _ e j
  rw [readLin,k,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  ring

lemma pinned.all (z : pinned t w S) (q : Point) (n : ∀ j, w j≠0)
    (h : ∀ f∈positionEquations S, eval q f=0) : Along t w q := by
  intro j
  obtain ⟨i,u⟩ := Function.ne_iff.mp (n j)
  refine ofRows (show w j i≠0 from u) (fun l => ?_)
  have a := h _ (z.rows j i l)
  rwa [readLin] at a

lemma spans {q : Point} : Along t w q ↔ ∃ a b, q=spanOf t w a b := by
  constructor
  · intro u
    obtain ⟨a,k⟩ := u false
    obtain ⟨b,l⟩ := u true
    have e := base_alt t (a • w false) (b • w true)
    exact ⟨a,b,unique (t:=t) (k.trans e.1.symm) (l.trans e.2.symm)⟩
  rintro ⟨a,b,rfl⟩
  have e := base_alt t (a • w false) (b • w true)
  rintro (_|_)
  · exact ⟨a,e.1⟩
  exact ⟨b,e.2⟩

theorem locus (n : ∀ j, w j≠0) (z : pinned t w S) (e : fills t w S) (q : Point) :
    (∀ f∈positionEquations S, eval q f=0) ↔ ∃ a b, q=spanOf t w a b := by
  refine ⟨fun l => spans.mp (z.all q n l),?_⟩
  rintro ⟨a,b,rfl⟩ f k
  exact e f k _ _

end
end Three.Stretch

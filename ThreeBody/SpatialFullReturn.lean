module

public import ThreeBody.SpatialCartesian

/-! # An executable position program for the whole attainable time interval -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

namespace System

variable (s : System) (X V : Trio) (h : Ordinary X)

/-- A single physical motion works for all requests. There is no
assumption on angular momentum or on separation after the start. -/
theorem full_program :
    ∃ D f, MaximalFlight s.physical (points X) (points V) D f ∧
      ∀ (t : Number) (ε : ℚ), 0 < ε →
        (∀ d y, s.ask X V h t ε d = some y → y.Correct ε t.val D f) ∧
        (t.val ∈ D ↔ ∃ y, ∀ᶠ d in atTop, s.ask X V h t ε d = some y) ∧
        (s.CanAnswer X V h t ε ↔ t.val ∈ D) := by
  obtain ⟨D,f,H⟩ := spatial s.physical (points X) (points V) h
  exact ⟨D,f,H,fun _ _ he => ⟨fun _ _ => certified h H he,complete h H he,can_answer h H he⟩⟩

def Rotating := ∃ x y, s.physical.angular (points X) (points V) x y ≠ 0

variable {s X V}

theorem always (ha : s.Rotating X V) (t : Number) {ε : ℚ} (he : 0 < ε) :
    s.CanAnswer X V h t ε := by
  obtain ⟨D,f,H⟩ := spatial s.physical (points X) (points V) h
  obtain ⟨x,y,hn⟩ := ha
  rw [can_answer h H he,H.all x y hn]
  exact mem_univ _

/-- No search limit, trajectory bound, coefficient data or chart choice.
Both proof arguments are erased when this program runs. -/
def predict (s : System) (X V : Trio) (h : Ordinary X)
    (ha : s.Rotating X V) (t : Number) (ε : ℚ) (he : 0 < ε) : Result :=
  s.answer X V h t ε (always h ha t he)

theorem global_program (ha : s.Rotating X V) :
    ∃ f, MaximalFlight s.physical (points X) (points V) univ f ∧
      ∀ (t : Number) (ε : ℚ) (he : 0 < ε),
        (s.predict X V h ha t ε he).Correct ε t.val univ f := by
  obtain ⟨D,f,H⟩ := spatial s.physical (points X) (points V) h
  have heq : D = univ := by
    obtain ⟨x,y,hn⟩ := ha
    exact H.all x y hn
  subst D
  exact ⟨f,H,fun t _ he => answer_ok h H he (always h ha t he)⟩

end System

end ThreeBody.Space.Enclosures

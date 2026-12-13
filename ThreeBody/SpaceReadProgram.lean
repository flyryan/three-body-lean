module

public import ThreeBody.SpaceReadOrdinary

/-! # The ordinary Cartesian solver at the exact signed collision time -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

variable {sys : Enclosures.System} {a : Cartesian} {ε : ℚ}

/-- Evaluable solely from names of the masses, three positions, three
velocities, query time and tolerance. The proof arguments are erased. -/
structure Global (sys : Enclosures.System) (a : Cartesian) : Prop where
  ordinary : Ordinary a.x
  full : ∃ f, MaximalFlight sys.physical (points a.x) (points a.v) univ f

lemma Matches.global (ha : Matches a sys.physical e z t) (H : Run sys.physical e z)
    (hall : lifetime sys.physical e z = univ) : Global sys a :=
  ⟨ha.1,_,ha.maximal H hall⟩

theorem Global.can (h : Global sys a) (b : Number) (he : 0 < ε) :
    sys.CanAnswer a.x a.v h.ordinary b ε := by
  obtain ⟨f,hf⟩ := h.full
  exact (Enclosures.System.can_answer h.ordinary hf he).mpr (mem_univ _)

def solve (sys : Enclosures.System) (a : Cartesian) (h : Global sys a)
    (ε : ℚ) (he : 0 < ε) : Result :=
  sys.answer a.x a.v h.ordinary a.time ε (h.can a.time he)

def limit (sys : Enclosures.System) (a : Cartesian) (h : Global sys a) (ε : ℚ) (j : ℕ) :=
  sys.ask a.x a.v h.ordinary a.time ε j

def Reaches (M : Masses) (p : Phase) (ε : ℚ) (y : Result) : Prop :=
  y.certificate.verify (ε/2) = some y.certificate.output ∧
    ‖pos M p - Search.realize y.xyz‖ < (ε:ℝ)

theorem Matches.reaches (ha : Matches a sys.physical e z t) (H : Run sys.physical e z)
    {y : Result}
    (hc : y.Correct ε a.time.val univ (fun r => orbit sys.physical e z (t+r))) :
    Reaches sys.physical (z 0) ε y := by
  obtain ⟨hv,_,he⟩ := hc
  simp only [ha.2.2.2,add_neg_cancel,H.starts.1] at he
  exact ⟨hv,he⟩

theorem solve_ok (ha : Matches a sys.physical e z t) (H : Run sys.physical e z)
    (hall : lifetime sys.physical e z = univ) (h : Global sys a) (he : 0 < ε) :
    Reaches sys.physical (z 0) ε (solve sys a h ε he) :=
  ha.reaches H (Enclosures.System.answer_ok h.ordinary (ha.maximal H hall) he (h.can _ he))

theorem limit_ok (ha : Matches a sys.physical e z t) (H : Run sys.physical e z)
    (hall : lifetime sys.physical e z = univ) (h : Global sys a) (he : 0 < ε)
    {y : Result} (hy : limit sys a h ε j = some y) :
    Reaches sys.physical (z 0) ε y :=
  ha.reaches H (Enclosures.System.certified h.ordinary (ha.maximal H hall) he hy)

theorem limit_complete (h : Global sys a) (he : 0 < ε) :
    ∃ y, ∀ᶠ j in atTop, limit sys a h ε j = some y := by
  obtain ⟨f,hf⟩ := h.full
  exact (Enclosures.System.complete h.ordinary hf he).mp (mem_univ _)

end Reading

end ThreeBody.Space

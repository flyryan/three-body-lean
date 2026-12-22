import WindowUniform

/-! A finite test on a connected regular Newtonian motion, with an explicit exceptional set. -/
namespace Three.Window
noncomputable section
open Symmetry RealPhase RealPhase.Data RealPhase.Data.Trace
variable {m : Data} {I K : Set ℝ} {p v : ℝ → Triple} {s t : ℝ}
  {ι : Type} [Fintype ι] {F : ι → Phase} {n : ℕ} {f : Phase}


def point (p v : ℝ → Triple) (s : ℝ) := observe (relative (p s,v s))
def along (p v : ℝ → Triple) (f : Phase) (s : ℝ) := point p v s f

variable (c : m.CartesianMotion I p v)
include c

lemma first (j : s∈I) (f : Phase) :
    HasDerivAt (along p v f) (along p v (m.derivative f) s) s :=
  c.project.chain j f

lemma generic (j : s∈I) (F : ι → Phase) :
    ∃ b : Phase, b ∉ equationsOf (arc I p v) ∧ ∀ t∈I, along p v b t≠0 →
      sufficient m.derivative (point p v t) sc F (equationsOf (arc I p v)) (Fintype.card ι) := by
  have h : (equationsOf (arc I p v)).IsPrime := by
    rw [exact_ideal c j]
    exact Trace.prime _ _
  obtain ⟨b,u,k⟩ := polynomial (B:=ℝ) (g:=sc) m.law m.Dconst h F le_rfl
  exact ⟨b,u,fun t e => k (point p v t) (exact_ideal c e)⟩

lemma lower (j : s∈I) (e : separates sc F (equationsOf (arc I p v)))
    (b : sufficient m.derivative (point p v s) sc F (equationsOf (arc I p v)) n) :
    Fintype.card ι≤n := by
  exact necessary (g:=sc) m.law m.Dconst (read_scalar (valid c _ (holds j))) e b

end
end Three.Window

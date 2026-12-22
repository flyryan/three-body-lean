import SampleGraphFinal

/-! Coordinate measurements on a tuple of real numbers. -/
namespace Three.SampleTuple
noncomputable section
open RealPhase SampleTerm
variable {ι κ : Type}


abbrev Input (ι A : Type) := ℝ → ℝ → (ι → ℝ) → A

def Row (w : Input ι (κ → ℝ)) : Prop := ∀ i, Term fun s t x => w s t x i

namespace Row

variable {w z : Input ι (κ → ℝ)} {f : Signal ι}

theorem fixed (v : κ → ℝ) : Row (ι:=ι) (fun _ _ _ => v) := fun _ => Term.const _

theorem coordinates (j : κ → ι) : Row (fun _ _ x => x ∘ j) := fun _ => Term.var _

theorem scale (a : Row w) (c : Term f) :
    Row (fun s t x => f s t x • w s t x) := fun i => c.mul (a i)

theorem add (a : Row w) (b : Row z) :
    Row (fun s t x => w s t x + z s t x) := fun i => (a i).add (b i)

theorem sub (a : Row w) (b : Row z) :
    Row (fun s t x => w s t x - z s t x) := fun i => (a i).sub (b i)

theorem eq [Finite κ] (a : Row w) (b : Row z) :
    SampleTerm.Rule (fun s t x => w s t x = z s t x) := by
  refine (SampleTerm.Rule.all (P:=fun i s t x => w s t x i = z s t x i)
    fun i => (a i).eq (b i)).congr fun _ _ _ => funext_iff.symm

theorem ne [Finite κ] (a : Row w) (b : Row z) :
    SampleTerm.Rule (fun s t x => w s t x ≠ z s t x) := (a.eq b).deny

theorem poly (a : Row w) (p : MvPolynomial κ ℝ) :
    Term (fun s t x => MvPolynomial.eval (w s t x) p) :=
  Term.evaluate (F:=fun i s t x => w s t x i) a p

end Row

end
end Three.SampleTuple

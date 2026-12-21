module

public import LineZero.Chart

@[expose] public section
noncomputable section
namespace LineZero
open scoped Matrix Classical
open Four Beam LineGuard Strait
variable {m X Y Z : Label → ℝ} {u v t s l n k : ℝ}
open EqualStep Tilt Horizon Set Filter Topology LinePencil
variable {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {U B : Four.Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ ν σ p δ : ℝ}


abbrev Picture := (Label → ℝ) × (Label → ℝ)

def pitch (m X Y : Label→ℝ) :=
  -4*LineGuard.knot X Y (pair m X)/LineGuard.bend X Y (gravity m X)

def template (m : Label→ℝ) (u v : ℝ) (e : ℝ×ℝ) : Picture :=
  let X:=sites u v
  let T:=shape e.1 e.2
  (X,pitch m X T • X+T)

/-- Two real columns of the asymptotic data, each read up to a
nonzero common multiplier. The other columns follow by the alignment. -/
def Fits (U B : Row Label ℝ) (w : Picture) :=
  ∃ o x y z,∃ α γ σ τ : ℝ, Alignment U B o x y z α 0 γ ∧ σ≠0 ∧ τ≠0 ∧
    (∀ i,axis U o x i=σ*w.1 i) ∧ ∀ i,axis B o y i=τ*w.2 i

def Covers (L : Finset Picture) (U B : Row Label ℝ) :=
  ∃ w∈L,Fits U B w

lemma fits (a : 2<u) (b : u<v) (d : 2≤v-u) (n : ¬LineCensus.PairedOrder m)
    (hc : Central m I Q V₀ U B ν) (flat : ∀ᶠ r in atTop,leanOn (Q r))
    (fr : Oblique U B x y z σ α 0 γ u v)
    (eq : ∀ i,axis B 0 y i=p*sites u v i+shape δ t i) :
    Fits U B (template (LineGuard.mass m) u v (point δ t)) := by
  have f:=LineBasis.portrait_family hc flat fr eq
  let ω:=unit δ t
  have z:ω≠0:=unit_ne f.depth
  have r:=((f.adjust (inv_ne_zero z)).low (fr.eq hc.inward)).2.1
  rw [inv_mul_eq_div,inv_mul_eq_div,inv_mul_eq_div] at r
  have j : pitch (LineGuard.mass m) (sites u v) (shape (δ/ω) (t/ω))=p/ω:=by
    apply (div_eq_iff (off a b d n hc flat fr eq)).mpr
    dsimp only [point]
    change -4*_ = p/ω*LineGuard.bend _ (shape (δ/ω) (t/ω)) _
    linear_combination -4*r
  refine ⟨_,_,_,_,_,_,_,_,fr.toAlignment,fr.ne,z,fr.coord,fun i=>?_⟩
  change axis B 0 y i=ω*((pitch (LineGuard.mass m) (sites u v)
    (shape (δ/ω) (t/ω)) • sites u v+shape (δ/ω) (t/ω)) i)
  rw [j,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eq,mul_add,←mul_assoc,mul_div_cancel₀ _ z]
  fin_cases i <;> simp [shape,mul_div_cancel₀ _ z]

end LineZero

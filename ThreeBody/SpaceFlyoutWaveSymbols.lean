module

public import ThreeBody.SpaceFlyoutWaveFactors

/-! # Symbolic derivative of one Laurent monomial -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
def combine {α : Type} [Add α] (f : Axis → α) : α :=
  f .turn + f .work + f .left + f .right + f .barLeft + f .barRight + f .range + f .pace

noncomputable def pairWith (x : State) (f : Axis → ℂ) :=
  combine (fun i => f i * Axis.rate x i)

lemma pair_add (x : State) (f g : Axis → ℂ) :
    pairWith x (fun i => f i + g i) = pairWith x f + pairWith x g := by
  rw [pairWith,pairWith,pairWith,combine,combine,combine]
  ring

lemma pair_scale (x : State) (f : Axis → ℂ) (c : ℂ) :
    pairWith x (fun i => c*f i) = c*pairWith x f := by
  simp only [pairWith,combine];ring

def Mode.turn (m : Mode) : ℤ := (m.b:ℤ) + m.c - m.a - m.d
def Mode.factor (m : Mode) (n : ℕ) : ℤ := 1 + 2*(n:ℤ) + m.e - m.k

/-- Contributions to the derivative of the scaled, distance-weighted term.
The work column already includes the derivative of the leading scale. -/
def Term.diff (t : Term) (n : ℕ) : Axis → Term
  | .turn => t.scale t.mode.turn
  | .work => t.scale (t.mode.factor n)
  | .left => ⟨{ t.mode with a := t.mode.a-1 },t.coeff*t.mode.a⟩
  | .right => ⟨{ t.mode with b := t.mode.b-1 },t.coeff*t.mode.b⟩
  | .barLeft => ⟨{ t.mode with c := t.mode.c-1 },t.coeff*t.mode.c⟩
  | .barRight => ⟨{ t.mode with d := t.mode.d-1 },t.coeff*t.mode.d⟩
  | .range => t.scale n
  | .pace => t.scale t.mode.e

set_option maxHeartbeats 1000000 in
lemma Term.derivative (h : Dynamics W s l) (hs : 0 < (W s).S) (t : Term) (n : ℕ) :
    Slope l s (fun v => ((W v).Z:ℂ)^n*t.val (W v))
      (((W s).Z:ℂ)^n * (pairWith (W s) (fun i => (t.diff n i).val (W s)) -
        (W s).χ*t.val (W s))) := by
  have hd := (((((((Factor.left h t.mode.a).prod (Factor.right h t.mode.b)).prod
    (Factor.barLeft h t.mode.c)).prod (Factor.barRight h t.mode.d)).prod
    (Factor.speed h hs t.mode.e)).prod (Factor.spin h t.mode.k)).prod
    (Slope.constant l s (Mode.sign t.mode.i))).scale t.coeff
  apply ((Factor.distance h n).prod hd).change_rate
  simp only [pairWith,combine,diff,scale,val,Mode.val,Mode.factor,Mode.turn,
    show Axis.rate (W s) .turn = Complex.I from rfl,
    show Axis.rate (W s) .work = (↑(W s).χ : ℂ) from rfl]
  push_cast
  ring

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space

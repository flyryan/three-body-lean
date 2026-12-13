module

public import ThreeBody.SpaceSharedRetry

/-! # Rational sign comparisons and a finite test of every one of the four candidates -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

def Point.residual (p : Point) (target : ℚ) := p.data.2.1 - target*p.data.2.2

lemma Point.real_time (p : Point) : p.real.2.1 = (p.data.2.1:ℝ) :=
  (show (p.data.2.1:ℝ) = p.real.2.1 from p.rep.time).symm

lemma Point.real_height (p : Point) : p.real.2.2 = (p.data.2.2:ℝ) :=
  (show (p.data.2.2:ℝ) = p.real.2.2 from p.rep.height).symm

lemma Point.real_residual (p : Point) (target : ℚ) :
    (p.residual target:ℝ) = timeResidual target p.real := by
  rw [residual,timeResidual,Rat.cast_sub,Rat.cast_mul,real_time,real_height]

def compareRat (P : Plan) (target : ℚ) (back : Bool) (p : Point) :=
  let r := p.residual target
  decide ((if back then -r else r) + (1+|target|)*Search.noise P.bits < 0)

lemma cast_noise (k : ℕ) : (Search.noise k:ℝ) = (1/2:ℝ)^k := by
  rw [Search.noise,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]

lemma compareRat_eq (P : Plan) (target : ℚ) (back : Bool) (p : Point) :
    compareRat P target back p = compareAt P target back p.real := by
  unfold compareRat compareAt prior along
  cases back <;> simp only [Bool.false_eq_true,ite_eq_left,ite_eq_right,not_false_eq_true,
    ← p.real_residual,← cast_noise]
  all_goals
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    norm_cast

noncomputable def realTicket (w : Ticket P Point) : Ticket P Sphere :=
  (w.1,w.2.1.real,w.2.2.real)

def tryTicket (target tol : ℚ) (w : Ticket P Point) : Bool :=
  let l := left P.nodes w.1.2.2
  let r := right P.nodes w.1.2.2
  let d := Search.noise P.bits
  let margin := (1+|target|)*d
  let spread := d + 12 * (r-l)
  let h := w.2.1.data.2.2
  decide (l < r ∧ max |l| |r| ≤ 1/2 ∧
    w.2.1.residual target + margin < 0 ∧ margin < w.2.2.residual target ∧
    spread < 1 ∧ 2 * spread < h ∧ 32 * spread < tol*h^3)

lemma ticket_iff (target tol : ℚ) (w : Ticket P Point) :
    tryTicket target tol w = true ↔ ValidTicket target tol (realTicket w) := by
  simp only [tryTicket,ValidTicket,realTicket,decide_eq_true_eq]
  rw [show ∀ (d : ℝ) (l r : ℚ) (A B : Sphere),
    Bracket target tol d l r A B ↔
    l < r ∧ edgeBound l r ≤ 1/2 ∧ timeResidual target A + (1+|(target:ℝ)|)*d < 0 ∧
    (1+|(target:ℝ)|)*d < timeResidual target B ∧ span d l r < 1 ∧
    2 * span d l r < A.2.2 ∧ 32 * span d l r < (tol:ℝ)*A.2.2^3 from by
      intro d l r A B
      exact ⟨fun h => ⟨h.order,h.inside,h.before,h.after,h.small,h.height,h.precise⟩,
        fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩]
  simp only [edgeBound,span,← cast_noise,← Point.real_residual,Point.real_height]
  norm_cast
  rw [show (1:ℝ)/2 = ((1/2:ℚ):ℝ) by norm_num,Rat.cast_le]

end Shared
end Horizon

end ThreeBody.Space

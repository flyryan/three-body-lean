module

public import ThreeBody.SpaceFlyoutWaveRequest

/-! # Repeatedly enclosing the selected launch from its implicit equation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
/-- A symmetric allowance in the units used by the integer evaluator. -/
def margin (n : ℕ) (q : ℚ) : Ball := ⟨0,upper (point n q)⟩
def seed (n : ℕ) := margin n (1/200000)

lemma margin_ok (h : |x| ≤ (q:ℝ)) : Holds n (margin n q) x := by
  have h0 : Enclosures.read n 0 = 0 := by simp [Enclosures.read]
  simpa only [Holds,margin,h0,sub_zero] using h.trans (point_ok n q).right

lemma seed_ok (h : Slow.selects p k) : Holds n (seed n) k := by
  obtain ⟨D,f,g⟩ := h
  apply margin_ok
  push_cast; exact g.tiny_k

structure Formula where
  poly : Series
  price : ℚ

def proposal (C : Config) : Option Formula :=
  (Propose.solve C).map fun (P,d) => ⟨compress P,tailCost C d⟩

def Formula.Sound (f : Formula) (p k : ℝ) :=
  |k+(frequency k)⁻¹ * (f.poly.val (realState p k)).re| ≤ (f.price:ℝ)

lemma proposal_sound {C : Config} {f : Formula} (hp : C.speed.Allows p)
    (h : Slow.selects p k) (hv : proposal C = some f) : f.Sound p k := by
  obtain ⟨⟨P,d⟩,hs,rfl⟩ := Option.map_eq_some_iff.mp hv
  simp only [Formula.Sound,compress_eq]
  exact launch_bound hp (Propose.solved hs) h

namespace Formula

def improve (f : Formula) (d : Request) (n : ℕ) (b : Ball) : Ball :=
  let u := make n (d.velocity n b) b
  minus (margin n f.price) (u.evaluate n f.poly)

def iterate (f : Formula) (d : Request) (n : ℕ) : ℕ → Ball
  | 0 => seed n
  | i+1 => f.improve d n (f.iterate d n i)

variable {d : Request} {f : Formula}

lemma improve_ok (h : Slow.selects p k) (hd : d.Matches n p k)
    (hn : 0 < n) (hv : f.Sound p k) (hb : Holds n b k) :
    Holds n (f.improve d n b) k := by
  obtain ⟨D,f₀,g⟩ := h
  have hu := make_ok hn g.fast g.tiny_k (Request.speed_ok hd hn g.fast hb) hb
  exact convert_ball ((margin_ok hv).sub (Cache.evaluate_ok hu f.poly)) (by ring)

theorem iterate_ok (h : Slow.selects p k) (hd : d.Matches n p k)
    (hn : 0 < n) (hv : f.Sound p k) (i : ℕ) :
    Holds n (f.iterate d n i) k := by
  induction i with
  | zero => exact seed_ok h
  | succ i ih => exact improve_ok h hd hn hv ih

end Formula

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space

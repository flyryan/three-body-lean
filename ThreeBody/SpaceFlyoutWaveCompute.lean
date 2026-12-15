module

public import ThreeBody.SpaceFlyoutWaveContract

/-! # Finite speed and energy enclosures for the exact singular-limit launch -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Numerical
open Sparse Enclosures
variable {p k x y t : ℝ} {m n : ℕ} {q : ℚ} {a b : Ball}
namespace Request

/-- The velocity range used in the tail bound comes from the input and
the initial, coarse spin enclosure. -/
def sweep (d : Request) (n : ℕ) : Speed :=
  let v := d.velocity n (seed n)
  ⟨max 1 (readQ n (lower v)),readQ n (upper v)⟩

def config (d : Request) (n N : ℕ) : Config := ⟨d.sweep n,N⟩

def answer (d : Request) (n N rounds : ℕ) : Option Ball :=
  (proposal (d.config n N)).map fun f => f.iterate d n rounds

variable {d : Request} {N i : ℕ}

lemma sweep_ok (h : Slow.selects p k) (hd : d.Matches n p k) (hn : 0 < n) :
    (d.sweep n).Allows p := by
  have hp : 1 ≤ p := by obtain ⟨D,f,g⟩ := h;exact g.fast
  have hu := speed_ok hd hn hp (seed_ok h)
  rw [Speed.Allows,sweep]
  dsimp only
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left 1 _),?_,?_⟩
  · rw [Rat.cast_max,Rat.cast_one,readQ_eq]
    exact max_le hp hu.left
  · rw [readQ_eq]
    exact hu.right

/-- Every returned dyadic interval, at any positive precision, contains *every*
selected launch compatible with the data, even for interval-valued measurements. -/
theorem answer_ok (h : Slow.selects p k) (hd : d.Matches n p k) (hn : 0 < n)
    (hv : d.answer n N i = some a) : Holds n a k := by
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp hv
  exact Formula.iterate_ok h hd hn (proposal_sound (sweep_ok h hd hn) h hf) _

theorem interval (h : Slow.selects p k) (hd : d.Matches n p k) (hn : 0 < n)
    (hv : d.answer n N i = some a) :
    (readQ n (lower a):ℝ) ≤ k ∧ k ≤ (readQ n (upper a):ℝ) := by
  have hm := answer_ok h hd hn hv
  rw [readQ_eq,readQ_eq]
  exact ⟨hm.left,hm.right⟩

end Request

end Tidal.Shooting.Wave.Numerical

end ThreeBody.Space

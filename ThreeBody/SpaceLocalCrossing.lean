module

public import ThreeBody.SpaceLocalShift

/-! # A single Cartesian experiment covering the start, collision and separated target -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

open ThreeBody.Release
open Enclosures hiding Point
variable {d : Input} {p : Params Cell} {i : Row Cell} {f : ℝ → Phase}
  {c : Circuit.Plan} {vs : List Choice} {ys : Path} {v : Answer}
  {X : Sphere} {T : ℝ} {ε y₂ y₃ : ℚ} {u : Target}

open Horizon.Shared (compact outputBits compact_error)
variable {sys : Enclosures.System} {X₀ V₀ : Trio} {h₀ : Ordinary X₀} {t₀ : Number}
  {D : Set ℝ} {F : ℝ → Triple3} {res : Search.Positions}

open Reading
variable {a : Example} {q r₀ : ℚ} {h : Genuine a} {hq : Offset q}
  {b : Cartesian} {ho : Ordinary b.x} {j₀ : ℕ} {Y : Search.Positions}

variable {η : ℚ}

/-- An ordinary sample from an exact binary fixture. The initial chart data
and the clock of the contact are converted to ordinary real names. -/
def sample (a : Example) (h : Genuine a) (c : Circuit.Plan) (q : ℚ)
    (hq : Offset q) (k : ℕ) : Cartesian := primeRow k (initial a h c q hq)

lemma sample_matches (hm : Model a e f) (h : Genuine a) (c : Circuit.Plan) (hq : Offset q)
    (k : ℕ) : Matches (sample a h c q hq k) a.sys.physical e f
      (stamp (diskPath a.sys.physical e f q)) :=
  (hm.matches h c hq).prime _

lemma sample_valid (a : Example) (h : Genuine a) (c : Circuit.Plan) (q : ℚ)
    (hq : Offset q) (k : ℕ) : Ordinary (sample a h c q hq k).x :=
  prime_ordinary k (initial_global c h hq).ordinary

def experiment (a : Example) (h : Genuine a) (c : Circuit.Plan)
    (q : ℚ) (hq : Offset q) (k : ℕ) (vs : List Choice) :=
  let b := sample a h c q hq k
  evolve c k a.sys b.x b.v (sample_valid a h c q hq k) vs

def relative (a : Example) (h : Genuine a) (c : Circuit.Plan)
    (q : ℚ) (hq : Offset q) (k : ℕ) (ys : Path) (r ε : ℚ) (n : ℕ) :=
  let b := sample a h c q hq k
  physical k a.sys b.x b.v (sample_valid a h c q hq k) ys (shiftTime b r) ε n

lemma relative_ok (hm : Model a e f) (hb : experiment a h c q hq k vs = some ys)
    (he : 0 < ε) (hy : relative a h c q hq k ys r₀ ε n = some res) :
    ‖orbit a.sys.physical e f r₀ - Search.realize res‖ < (ε:ℝ) :=
  shifted (sample_matches hm h c hq k) hm.run hm.forever hb he hy

/-- A correctly resolved ordinary start and final query on opposite sides
of the known contact. The two answers use one shared calculation. -/
theorem crossing (hm : Model a e f) (hb : experiment a h c q hq k vs = some ys)
    (he : 0 < ε) (hy : relative a h c q hq k ys 0 ε n = some res)
    (hd : 0 < η) (hz : relative a h c q hq k ys r₀ η j₀ = some Y)
    (hopp : q * r₀ < 0) (hs : separated η Y = true) :
    let t := stamp (diskPath a.sys.physical e f q)
    let Q := orbit a.sys.physical e f
    t * (r₀:ℝ) < 0 ∧ Sundman.ordinary (Q t) ∧ ¬Sundman.ordinary (Q 0) ∧
    Sundman.ordinary (Q r₀) ∧ ‖Q 0 - Search.realize res‖ < (ε:ℝ) ∧
    ‖Q r₀ - Search.realize Y‖ < (η:ℝ) := by
  have hhit := relative_ok hm hb he hy
  rw [Rat.cast_zero] at hhit
  have hfar := relative_ok hm hb hd hz
  refine ⟨?_,hm.clear hq,?_,separated_ok hs hfar,hhit,hfar⟩
  · obtain ⟨hl,hr⟩ := signed_time hm.run hq
    rcases mul_neg_iff.mp hopp with ⟨hp,hn⟩|⟨hn,hp⟩
    · exact mul_neg_of_pos_of_neg (hr hp) (by exact_mod_cast hn)
    exact mul_neg_of_neg_of_pos (hl hn) (by exact_mod_cast hp)
  have hc := hm.ordinary (t := 0) (by
    rw [abs_zero]
    exact mul_nonneg (by norm_num) (width_pos _ _).le)
  rw [hm.run.globe_zero] at hc
  simpa [stamp,pack] using hc

end Local

end ThreeBody.Space

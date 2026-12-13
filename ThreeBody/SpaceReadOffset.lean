module

public import ThreeBody.SpaceReadModels

/-! # Any rational nonzero half step gives an ordinary data set -/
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

def Offset (q : ℚ) := q ≠ 0 ∧ |q| ≤ 1/2

variable {a : Example} {ε : ℚ} {h : Genuine a} {hq : Offset q}

lemma Offset.lt (hq : Offset q) : |q| < 1 := hq.2.trans_lt (by norm_num)

lemma Offset.within (hq : Offset q) {d : ℝ} (hd : 0 < d) :
    |expanded d q| ≤ 12 * d := by
  have hu : |(q:ℝ)| ≤ 1/2 := by
    rw [show (1:ℝ)/2 = ((1/2:ℚ):ℝ) by norm_num,←Rat.cast_abs,Rat.cast_le]
    exact hq.2
  exact (Steps.half_width hd hu).trans (by linarith)

lemma Offset.away (hq : Offset q) {d : ℝ} (hd : 0 < d) : expanded d q ≠ 0 := by
  intro he
  have hw := (expanded_strict hd).injOn (abs_lt.mp (interior hq.lt))
    (show (0:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
    (he.trans (expanded_zero d).symm)
  exact hq.1 (by exact_mod_cast hw)

def sampler (a : Example) (h : Genuine a) (c : Circuit.Plan) (q : ℚ) (hq : Offset q) : Sampler :=
  readPoint c a.seed.input (h.usable.ready c) q hq.lt

lemma Model.computes (hm : Model a e z) (h : Genuine a) (c : Circuit.Plan) (hq : Offset q) :
    Computes (sampler a h c q hq) (diskPath a.sys.physical e z q) :=
  disk_sample hm.run (Seed.describes hm.spec) _ hq.lt

lemma Model.clear (hm : Model a e z) (hq : Offset q) :
    Sundman.ordinary (orbit a.sys.physical e z (stamp (diskPath a.sys.physical e z q))) :=
  (hm.ordinary (hq.within (width_pos _ _))).mpr (hq.away (width_pos _ _))

lemma regular (c : Circuit.Plan) (h : Genuine a) (hq : Offset q) :
    RegularSample (sampler a h c q hq) := by
  obtain ⟨e,z,hm⟩ := h
  exact ⟨_,hm.computes _ c hq,globe_positive _ _ _ _,(globe_regular hm.run _).mp (hm.clear hq)⟩

/-- Once this function returns, the ordinary solver needs no contact data. -/
@[noinline] def initial (a : Example) (h : Genuine a) (c : Circuit.Plan) (q : ℚ)
    (hq : Offset q) : Cartesian :=
  recover a.sys (sampler a h c q hq) (regular c h hq)

lemma Model.matches (hm : Model a e z) (h : Genuine a) (c : Circuit.Plan) (hq : Offset q) :
    Matches (initial a h c q hq) a.sys.physical e z
      (stamp (diskPath a.sys.physical e z q)) :=
  recover_ok hm.run (hm.computes h c hq) _ (hm.clear hq)

theorem initial_global (c : Circuit.Plan) (h : Genuine a) (hq : Offset q) :
    Global a.sys (initial a h c q hq) := by
  obtain ⟨e,z,hm⟩ := h
  exact (hm.matches _ c hq).global hm.run hm.forever

theorem initial_reaches (hm : Model a e z) (c : Circuit.Plan) (h : Genuine a)
    (hq : Offset q) (he : 0 < ε) :
    Reaches a.sys.physical (z 0) ε
      (solve a.sys (initial a h c q hq) (initial_global c h hq) ε he) :=
  solve_ok (hm.matches h c hq) hm.run hm.forever _ he

theorem initial_partial (hm : Model a e z) (c : Circuit.Plan) (h : Genuine a)
    (hq : Offset q) (he : 0 < ε) {y : Result}
    (hy : limit a.sys (initial a h c q hq) (initial_global c h hq) ε j = some y) :
    Reaches a.sys.physical (z 0) ε y :=
  limit_ok (hm.matches h c hq) hm.run hm.forever _ he hy

end Reading

end ThreeBody.Space

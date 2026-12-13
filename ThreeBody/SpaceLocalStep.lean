module

public import ThreeBody.SpaceLocalCell

/-! # A local defect certificate for the full 26-coordinate differential equation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Local
open Arithmetic
variable {M : Masses} {e t s x y z : ℝ} {k n m r j : ℕ}

variable {C : Config} {a : Row Cell} {p : Params Cell} {L : ℚ} {b : Row Jet}
    {f : ℝ → Sphere} {X : Sphere}

/-- Continuous scalar observation of any of the twenty-six coordinates. -/
noncomputable def observe (i : Coord) : Sphere →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v => sample v i
    map_add' := by
      intro u v
      apply Complex.ofReal_injective
      rw [Complex.ofReal_add,←encode_apply,←encode_apply,←encode_apply,map_add]
      rfl
    map_smul' := by
      intro a v
      change sample (a • v) i = a * sample v i
      apply Complex.ofReal_injective
      rw [Complex.ofReal_mul,←encode_apply,←encode_apply,map_smul]
      rfl }

theorem time_derivative (hf : ∀ u, HasDerivAt f (sphereField M e (f u)) u)
    (i : Coord) (L s x : ℝ) :
    HasDerivAt (fun t => sample (f (s + L*t)) i)
      (L * sample (sphereField M e (f (s + L*x))) i) x := by
  have ht : HasDerivAt (fun t : ℝ => s + L*t) L x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul L).const_add s)
  have hv : HasDerivAt (fun t => sample (f t) i) (sample (sphereField M e (f (s+L*x))) i)
      (s+L*x) := (observe i).hasFDerivAt.comp_hasDerivAt _ (hf _)
  rw [mul_comm L (sample _ _)]
  exact hv.comp x ht

/-- Materialize the complete field once per step. -/
@[noinline] def calculate (C : Config) (p : Params Cell) (L : ℚ) (b : Row Jet) : Row Jet :=
  let a := literal C L
  let v := vectorField (ops C) (mapParams Cell.jet p) b
  mapRow (product C a) v

def tests (C : Config) (a : Row Cell) (b d : Row Jet) : Bool :=
  decide (∀ i : Coord, fits (output a i) (output b i) = true ∧
    passes C.growth (output b i) (output d i) = true)

def check (C : Config) (p : Params Cell) (a : Row Cell) (L : ℚ) (b : Row Jet) : Bool :=
  tests C a b (calculate C p L b)

def endpoint (C : Config) (b : Row Jet) := mapRow (Jet.endCell C.growth) b

lemma calculate_ok (hx : x ∈ Icc (0:ℝ) 1)
    (hp : Represents (Member C.bits) p M e t)
    (hb : Tracks (Inside C x) (output b) X) (L : ℚ) (i : Coord) :
    Inside C x (output (calculate C p L b) i) (L * sample (sphereField M e X) i) := by
  rw [calculate,←map_output]
  have hv : RelRow (Inside C x) b X := hb.input_spec
  exact Inside.product hx (inside_literal _ hx _)
    ((vectorField_spec (models C hx) (maps_params hx hp) hv).output_spec i)

theorem valid_step (hf : ∀ u, HasDerivAt f (sphereField M e (f u)) u)
    (hp : Represents (Member C.bits) p M e t)
    (ha : Tracks (Member C.bits) (output a) (f s)) (hc : check C p a L b = true)
    (hx : x ∈ Icc (0:ℝ) 1) :
    Tracks (Inside C x) (output b) (f (s + L*x)) := by
  have h := of_decide_eq_true hc
  let d := fun i u => unit C.bits * sample (f (s + L*u)) i - ev (output b i).p u
  let g := fun i u => unit C.bits * (L * sample (sphereField M e (f (s + L*u))) i) -
    ev (derivative (output b i).p) u
  let w := fun i => ((output b i).rad:ℝ)
  have h₀ (i : Coord) : |d i 0| < w i := by
    simpa only [d,w,mul_zero,add_zero] using fits_ok (ha i) (h i).1
  have hd (i : Coord) (u : ℝ) : HasDerivAt (d i) (g i u) u :=
    ((time_derivative hf i L s u).const_mul (unit C.bits)).sub (ev_deriv _ u)
  suffices ∀ i, |d i x| < w i * weight C.growth x from fun i => (this i).le
  apply tube h₀ hd _ hx
  intro u hu he i
  have hu' := Ioo_subset_Icc_self hu
  have hv : Tracks (Inside C u) (output b) (f (s + L*u)) := fun a => (he a).le
  exact passes_ok hu' (calculate_ok hu' hp hv L i) (h i).2

theorem valid_end (hf : ∀ u, HasDerivAt f (sphereField M e (f u)) u)
    (hp : Represents (Member C.bits) p M e t)
    (ha : Tracks (Member C.bits) (output a) (f s)) (hc : check C p a L b = true) :
    Tracks (Member C.bits) (output (endpoint C b)) (f (s + L)) := by
  have h := valid_step hf hp ha hc (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)
  rw [mul_one] at h
  intro i
  rw [endpoint,←map_output]
  exact end_cell (h i)

end Local

end ThreeBody.Space

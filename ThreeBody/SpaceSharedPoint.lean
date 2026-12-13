module

public import ThreeBody.SpaceSharedFast
public import ThreeBody.SpaceArithRat
public import ThreeBody.SpaceArithCircuitPrice
public import ThreeBody.SpatialCompute

/-! # Rational vector data, the full 26-coordinate norm and normalization -/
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

structure Point where
  data : Row ℚ

instance : Inhabited Point := ⟨⟨input (fun _ => 0)⟩⟩

noncomputable def Point.real (p : Point) : Sphere := Search.lift (output p.data)

lemma Point.sample_eq (p : Point) (i : Coord) :
    sample p.real i = ((output p.data i:ℚ):ℝ) := Search.lift_sample _ _

lemma Point.rep (p : Point) : RelRow Exact p.data p.real := by
  have h : Tracks Exact (output p.data) p.real := fun i => (p.sample_eq i).symm
  exact h.input_spec

lemma Point.exact {p : Point} {B : Sphere} (h : RelRow Exact p.data B) : p.real = B := by
  apply encode_injective
  funext i
  rw [encode_apply,encode_apply,p.sample_eq,show ((output p.data i:ℚ):ℝ) = _ from h.output_spec i]

lemma Point.error {p : Point} {B : Sphere} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |sample B i - ((output p.data i:ℚ):ℝ)| ≤ a) :
    ‖B - p.real‖ ≤ 2*a := by
  have h' : ‖encode (B - p.real)‖ ≤ a := by
    apply (pi_norm_le_iff_of_nonneg ha).mpr
    intro i
    rw [map_sub,Pi.sub_apply,encode_apply,encode_apply,p.sample_eq,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact h i
  exact (le_of_eq (congrArg norm (decode_encode (B - p.real)).symm)).trans
    ((decode_norm _).trans (mul_le_mul_of_nonneg_left h' (by norm_num)))

def Point.massSq (p : Point) :=
  rational.dotBlock p.data.1 p.data.1 + p.data.2.1^2 + p.data.2.2^2

theorem Point.sq_eq (p : Point) : (p.massSq:ℝ) = sq p.real := by
  have h : (rational.dotBlock p.data.1 p.data.1:ℝ) = dot p.real.1 p.real.1 :=
    rational_models.dotBlock p.rep.p p.rep.p
  rw [massSq,Steps.sq,sizeSq_eq,Rat.cast_add,Rat.cast_add,Rat.cast_pow,Rat.cast_pow,h,
    show (p.data.2.1:ℝ) = p.real.2.1 from p.rep.time,
    show (p.data.2.2:ℝ) = p.real.2.2 from p.rep.height]

def Point.normalize (p : Point) : Point :=
  ⟨rational.scaleRow (2/(1+p.massSq)) p.data⟩

theorem Point.normalize_eq (p : Point) : p.normalize.real = shrink p.real := by
  apply Point.exact
  apply rational_models.scaleRow _ p.rep
  unfold Exact
  rw [Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_one,p.sq_eq]

/-- Discard excess denominator bits at a reset. -/
def chop (n : ℕ) (r : ℚ) : ℚ :=
  (⌊r * 2^n⌋ : ℚ) / 2^n

lemma chop_error (n : ℕ) (r : ℚ) :
    |(r:ℝ) - (chop n r:ℝ)| ≤ (1/2:ℝ)^n := by
  have h₁ : (⌊r*2^n⌋ : ℚ) ≤ r*2^n := Int.floor_le _
  have h₂ : r*2^n < (⌊r*2^n⌋ : ℚ)+1 := Int.lt_floor_add_one _
  have h : |r - chop n r| ≤ (1/2:ℚ)^n := by
    have h' : |r - chop n r| * (2:ℚ)^n = |(r - chop n r) * 2^n| := by
      rw [abs_mul,abs_of_pos (by positivity : (0:ℚ) < 2^n)]
    rw [div_pow,one_pow,le_div_iff₀ (by positivity),h',sub_mul,chop,
      div_mul_cancel₀ _ (by positivity),abs_le]
    constructor <;> linarith only [h₁,h₂]
  have he : ((|r - chop n r|:ℚ):ℝ) ≤ (((1/2:ℚ)^n:ℚ):ℝ) := Rat.cast_le.mpr h
  simpa only [Rat.cast_abs,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using he

def Point.rounded (p : Point) (n : ℕ) : Point := ⟨mapRow (chop n) p.data⟩

lemma Point.rounded_error (p : Point) (n : ℕ) :
    ‖p.real - (p.rounded n).real‖ ≤ 2 * (1/2:ℝ)^n := by
  apply Point.error (by positivity)
  intro i
  rw [p.sample_eq,rounded,← map_output]
  exact chop_error _ _

end Shared
end Horizon

end ThreeBody.Space

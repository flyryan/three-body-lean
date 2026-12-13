module

public import ThreeBody.SpaceReadNames

/-! # The same clock origin at every new center -/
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

variable {a : Row Number} {p : Block Number}

/-- Reuse the physical parameters and replace only the spherical center. -/
def replaceSeed (d : Input) (a : Row Number) : Input :=
  ⟨d.params,fun i => (output a i).data⟩

theorem replaceSeed_ok (hd : Describes d M e (width M e) I) (ha : RelRow Value a A) :
    Describes (replaceSeed d a) M e (width M e) A := by
  refine ⟨hd.params,fun i => ?_⟩
  rw [←show (output a i).val = sample A i from ha.output_spec i]
  exact (output a i).rep

lemma height_pos (ha : RelRow Value a A) (hp : 0 < A.2.2) : 0 < a.2.2.val :=
  lt_of_lt_of_eq hp (show a.2.2.val = A.2.2 from ha.height).symm

def clockValue (a : Row Number) (h : 0 < a.2.2.val) : Number :=
  (a.2.2.recip h).times a.2.1

lemma clockValue_ok (ha : RelRow Value a A) (h : 0 < a.2.2.val) :
    (clockValue a h).val = stamp A := by
  rw [clockValue,Number.val_times,Number.val_recip,stamp,
    show a.2.2.val = A.2.2 from ha.height,show a.2.1.val = A.2.1 from ha.time]

def rawBlock (a : Row Number) (h : 0 < a.2.2.val) : Block Number :=
  numbers.scaleBlock (memo (a.2.2.recip h)) a.1

lemma rawBlock_ok (ha : RelRow Value a A) (h : 0 < a.2.2.val) :
    phaseOf (rawBlock a h) = unpack A := by
  have hs : Value (memo (a.2.2.recip h)) A.2.2⁻¹ := by
    rw [memo_eq,Value,Number.val_recip,show a.2.2.val = A.2.2 from ha.height]
  have hh := number_model.scaleBlock hs ha.p
  exact Prod.ext
    (Prod.ext (four_eq hh.u.one) (Prod.ext (four_eq hh.u.two) (four_eq hh.u.three)))
    (Prod.ext (four_eq hh.w.one) (Prod.ext (four_eq hh.w.two) (four_eq hh.w.three)))

def relativeClock (a b : Row Number) (ha : 0 < a.2.2.val) (hb : 0 < b.2.2.val) :=
  (clockValue b hb).minus (clockValue a ha)

lemma relativeClock_ok {b : Row Number} (ha : RelRow Value a A) (hb : RelRow Value b B)
    (h : 0 < a.2.2.val) (k : 0 < b.2.2.val) :
    (relativeClock a b h k).val = stamp B - stamp A := by
  rw [relativeClock,Number.val_minus,clockValue_ok ha,clockValue_ok hb]

end Reading

end ThreeBody.Space

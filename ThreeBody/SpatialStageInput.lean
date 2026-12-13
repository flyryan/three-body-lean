module

public import ThreeBody.SpatialMomentumInput

/-! # The initial row and system parameters from physical data -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def rootSize (p : Block Number) :=
  ((known 1).plus (numbers.dotBlock p p)).root

lemma rootSize_value (p : Block Number) :
    (rootSize p).val = √(1+sizeSq (phaseOf p)) := by
  have hd : (numbers.dotBlock p p).val = dot (phaseOf p) (phaseOf p) :=
    number_model.dotBlock (relateBlock p) (relateBlock p)
  rw [rootSize,Number.val_root,Number.val_plus,Number.val_known,Rat.cast_one,hd,sizeSq_eq]

lemma rootSize_pos (p : Block Number) : 0 < (rootSize p).val := by
  rw [rootSize_value]
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sizeSq_nonneg _))

def weightOf (p : Block Number) := (rootSize p).recip (rootSize_pos p)

theorem weightOf_ok (p : Block Number) : (weightOf p).val = height (phaseOf p) 0 := by
  rw [weightOf,Number.val_recip,rootSize_value,height]
  norm_num

def startRow (p : Block Number) : Row Number :=
  let h := memo (weightOf p)
  (numbers.scaleBlock h p,known 0,h)

lemma startRow_ok (p : Block Number) :
    RelRow Value (startRow p) (pack (phaseOf p) 0) := by
  have hh : Value (weightOf p) (height (phaseOf p) 0) := weightOf_ok p
  simp only [startRow,memo_eq]
  refine ⟨number_model.scaleBlock hh (relateBlock p),?_,hh⟩
  change Value (known 0) (height (phaseOf p) 0 * 0)
  rw [mul_zero]
  exact number_model.zero

lemma seed_ok (p : Block Number) :
    Tracks Rep (Number.data ∘ output (startRow p)) (pack (phaseOf p) 0) := by
  intro j
  have he : (output (startRow p) j).val = sample (pack (phaseOf p) 0) j :=
    (startRow_ok p).output_spec j
  rw [←he]
  exact Number.rep _

namespace System

variable (s : System)

def initial (X V : Trio) (h : Ordinary X) : Initial :=
  ⟨s.params (memo (s.energy X V h)),output (startRow (s.phase X V h))⟩

theorem initial_ok (X V : Trio) (h : Ordinary X) :
    let M := s.physical
    let e := M.energyOf (points X) (points V)
    Describes (s.initial X V h).input M e (width M e)
      (pack (prepare M (points X) (points V) (charts X h)) 0) := by
  dsimp only
  simp only [initial,memo_eq]
  rw [←s.val_energy X V h,←s.phase_ok X V h]
  exact ⟨s.params_ok _,seed_ok _⟩

def request (X V : Trio) (h : Ordinary X) (t : Number) : Request :=
  ⟨s.initial X V h,t,s.mass2,s.mass3⟩

theorem request_ok (X V : Trio) (h : Ordinary X) (t : Number) :
    RepresentsFlight (s.request X V h t) s.physical (points X) (points V) (charts X h) t.val :=
  ⟨charts_ok _ _,s.initial_ok _ _ h,t.rep,s.mass2_ok,s.mass3_ok⟩

end System

end ThreeBody.Space.Enclosures

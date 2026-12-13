module

public import ThreeBody.ExactThresholds

/-! # An exact, terminating launch test for rational input

The answers separate unconditional exclusion within the adopted continuation
class from exclusion before the first alignment. An inconclusive answer gives
neither an existence nor an impossibility claim.
-/
@[expose] public section
namespace ThreeBody.Exact

inductive Exclusion where
  | spin | equilateral | outward | inwardSpeed
deriving DecidableEq, Repr

inductive DirectExclusion where
  | nonradial | shapeDirection | shapeSpeed | pairTurn
deriving DecidableEq, Repr

inductive Verdict where
  | outsideDomain
  | direct
  | noCollision (why : Exclusion)
  | noDirect (why : DirectExclusion)
  | undecided
deriving DecidableEq, Repr

def Verdict.negative : Verdict → Bool
  | .noCollision _ | .noDirect _ => true
  | _ => false

namespace Parameters
variable {n : ℕ} (p : Parameters) {Q V : Triple n}

def classify (Q V : Triple n) : Verdict :=
  if regular Q then
    if p.hasSpin Q V then .noCollision .spin
    else if equalSides Q then
      if p.accepts Q V then .direct
      else if p.energy Q V = .lt then .noDirect .nonradial
      else .noCollision .equilateral
    else if p.energy Q V ≠ .lt ∧ p.inward Q V ≤ 0 then .noCollision .outward
    else if p.energy Q V ≠ .lt ∧ p.slow Q V = true then .noCollision .inwardSpeed
    else if 0 < gain Q V then
      if p.shapeSlow Q V then .noDirect .shapeSpeed
      else .undecided
    else .noDirect .shapeDirection
  else .outsideDomain

/-- The unresolved class, specified solely by the input tests. -/
def Remains (Q V : Triple n) : Prop :=
  regular Q = true ∧ p.hasSpin Q V ≠ true ∧ equalSides Q ≠ true ∧
  (p.energy Q V ≠ .lt → 0 < p.inward Q V ∧ p.slow Q V ≠ true) ∧
  0 < gain Q V ∧ p.shapeSlow Q V ≠ true

def Meaning (Q V : Triple n) : Verdict → Prop
  | .outsideDomain => ¬triangle (embed Q)
  | .direct => p.Direct Q V
  | .noCollision _ => ¬p.TotalCollision Q V
  | .noDirect _ => ¬p.Direct Q V
  | .undecided => p.Remains Q V

/-- All exits are checked against the Newtonian definitions. -/
theorem correct (Q V : Triple n) : p.Meaning Q V (p.classify Q V) := by
  unfold classify
  split
  next h =>
    split
    next hp => exact p.spin_exclusion hp
    next hp =>
      split
      next hs =>
        split
        next ha => exact p.accepts_sound h ha
        next ha =>
          split
          · exact mt (p.radial_or_equal h (Or.inr hs)).mpr ha
          next he => exact mt (p.equilateral_total h hs he).mpr ha
      next hs =>
        split
        next ha => exact p.not_inward h ha.1 ha.2
        next ha =>
          split
          next hb => exact p.too_slow h hs hb.1 hb.2
          next hb =>
            split
            next hg =>
              split
              next hw => exact p.shape_too_slow h hg hw
              next hw =>
                exact ⟨h,hp,hs,fun he => ⟨lt_of_not_ge fun hd => ha ⟨he,hd⟩,
                  fun h' => hb ⟨he,h'⟩⟩,hg,hw⟩
            next hg => exact mt (p.positive_gain h hs) hg
  next h => exact mt (regular_iff Q).mpr h

theorem undecided_iff (Q V : Triple n) : p.classify Q V = .undecided ↔ p.Remains Q V := by
  constructor
  · intro h
    have hc := p.correct Q V
    rw [h] at hc
    exact hc
  rintro ⟨h,hp,hs,he,hg,hw⟩
  have ha : ¬(p.energy Q V ≠ .lt ∧ p.inward Q V ≤ 0) :=
    fun hh => (he hh.1).1.not_ge hh.2
  have hb : ¬(p.energy Q V ≠ .lt ∧ p.slow Q V = true) :=
    fun hh => (he hh.1).2 hh.2
  unfold classify
  rw [ite_eq_left h,ite_eq_right hp,ite_eq_right hs,ite_eq_right ha,ite_eq_right hb,ite_eq_left hg,ite_eq_right hw]

theorem outside_iff (Q V : Triple n) :
    p.classify Q V = .outsideDomain ↔ ¬triangle (embed Q) := by
  constructor
  · intro h
    have hc := p.correct Q V
    rw [h] at hc
    exact hc
  intro h
  rw [classify,ite_eq_right (mt (regular_iff Q).mp h)]

theorem direct_iff (Q V : Triple n) :
    p.classify Q V = .direct ↔ regular Q = true ∧ p.accepts Q V = true := by
  constructor
  · unfold classify
    split_ifs <;> simp_all
  rintro ⟨h,ha⟩
  have hs : equalSides Q = true := ((Bool.and_eq_true _ _).mp
    (((Bool.and_eq_true _ _).mp ha).1)).1
  have hp : p.hasSpin Q V ≠ true := fun hg =>
    p.spin_exclusion hg (p.direct_implies_total (p.accepts_sound h ha))
  rw [classify,ite_eq_left h,ite_eq_right hp,ite_eq_left hs,ite_eq_left ha]

/-- A definitive yes or no for all radial data and all equilateral starts. -/
theorem complete (h : regular Q = true) (known : p.radial Q V = true ∨ equalSides Q = true) :
    (p.classify Q V = .direct ↔ p.Direct Q V) ∧
    ((p.classify Q V).negative = true ↔ ¬p.Direct Q V) := by
  have hy := p.direct_iff Q V
  rw [and_iff_right h,p.radial_or_equal h known] at hy
  refine ⟨hy,?_⟩
  have hu : p.classify Q V ≠ .undecided := by
    intro hu
    obtain ⟨_,_,hs,_,hg,_⟩ := (p.undecided_iff Q V).mp hu
    have hr := (p.radial_iff V h).mp (known.resolve_right hs)
    apply hg.not_ge
    have hh : Round.gain (embed Q) (embed V) = 0 := Round.gain_radial hr
    rw [← gain_cast] at hh
    exact (show gain Q V = 0 by exact_mod_cast hh).le
  have ho : p.classify Q V ≠ .outsideDomain :=
    fun hv => (p.outside_iff Q V).mp hv ((regular_iff Q).mp h)
  rw [← hy]
  cases hv : p.classify Q V <;> simp_all [Verdict.negative]

end Parameters
end ThreeBody.Exact

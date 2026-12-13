module

public import ThreeBody.ExactEnergy

/-! # An executable direct-collision decision on two classes of inputs -/
@[expose] public section
namespace ThreeBody.Exact.Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q V : Triple n}

def Direct (Q V : Triple n) : Prop :=
  ∃ t, Collapse p.real (embed Q) (p.real.center (embed V)) t (embed V)

def TotalCollision (Q V : Triple n) : Prop :=
  EventuallyCollides p.real (embed Q) (embed V)

theorem direct_implies_total (h : p.Direct Q V) : p.TotalCollision Q V := by
  obtain ⟨_,H⟩ := h
  exact of_direct H

def radial (Q V : Triple n) := decide (p.size Q*p.size V = p.inward Q V^2)

theorem radial_iff (V : Triple n) (h : regular Q = true) :
    p.radial Q V = true ↔ Radial (embed Q) (embed V) (rate p.real (embed Q) (embed V)) := by
  rw [radial,decide_eq_true_eq]
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real ((regular_iff Q).mp h))
  have hh : (p.size Q*p.size V = p.inward Q V^2) ↔
      p.real.spread (embed Q)*p.real.spread (embed V) =
        p.real.inward (embed Q) (embed V)^2 := by
    rw [← p.size_cast,← p.size_cast,← p.inward_cast]
    norm_cast
  rw [hh]
  constructor
  · exact fun hv => Radial.of_equality hi hv.le
  intro hv
  rw [hv.inward p.real,hv.kinetic p.real]
  ring

/-- Test the complete condition within the radial or equilateral class. -/
def accepts (Q V : Triple n) : Bool :=
  equalSides Q && p.radial Q V && (p.energy Q V == .lt || decide (0 < p.inward Q V))

theorem radial_or_equal (h : regular Q = true)
    (known : p.radial Q V = true ∨ equalSides Q = true) :
    p.accepts Q V = true ↔ p.Direct Q V := by
  have hq := (regular_iff Q).mp h
  have hi := Sundman.size_pos p.real (ordinary_triangle p.real hq)
  have hd : 0 < p.inward Q V ↔ 0 < rate p.real (embed Q) (embed V) := by
    rw [rate,lt_div_iff₀ hi,zero_mul,← p.inward_cast]
    norm_cast
  simp only [accepts,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    p.radial_iff V h,equilateral_iff,(p.energy_correct V h).1,hd,Direct]
  rcases known with hr|he
  · have hh := (p.radial_iff V h).mp hr
    rw [radial_decision p.real hq hh]
    simp [hh]
  have hh := (equilateral_iff Q).mp he
  rw [direct_equilateral_test p.real hq hh]
  simp [hh]

theorem accepts_sound (h : regular Q = true) (ha : p.accepts Q V = true) :
    p.Direct Q V := by
  have he : equalSides Q = true := ((Bool.and_eq_true _ _).mp
    (((Bool.and_eq_true _ _).mp ha).1)).1
  exact (p.radial_or_equal h (Or.inr he)).mp ha

theorem equilateral_total (h : regular Q = true) (hs : equalSides Q = true)
    (he : p.energy Q V ≠ .lt) : p.accepts Q V = true ↔ p.TotalCollision Q V := by
  rw [p.radial_or_equal h (Or.inr hs)]
  refine ⟨p.direct_implies_total,fun ht => ?_⟩
  have he' := not_lt.mp (mt (p.energy_correct V h).1.mpr he)
  have hq := (regular_iff Q).mp h
  have heq := (equilateral_iff Q).mp hs
  exact direct_of_contracts hq heq he' ((Sundman.equilateral_iff hq heq he').mp ht)

end ThreeBody.Exact.Parameters

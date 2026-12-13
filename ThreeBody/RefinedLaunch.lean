module

public import ThreeBody.DemandCompare

/-! # A second exact shape test for launches left undecided -/
@[expose] public section
namespace ThreeBody.Exact.Parameters
variable {n : ℕ} (p : Parameters) {Q V : Triple n}

def ratio (Q V : Triple n) :=
  p.shapeRate Q V / (p.light*(1-score Q)*p.inward Q V)

def improves (Q V : Triple n) :=
  let u := 1-score Q
  let r := p.ratio Q V
  decide (0 < p.inward Q V) && p.insufficient Q V u (basic u r) (extra u r)

theorem ratio_cast (Q V : Triple n) :
    (p.ratio Q V:ℝ) = p.real.ratio (embed Q) (embed V) := by
  unfold ratio
  push_cast
  rw [p.shapeRate_cast,p.light_cast,p.inward_cast,score_cast]
  rfl

theorem improves_iff (h : regular Q = true) (hs : equalSides Q ≠ true)
    (hg : 0 < gain Q V) (hd : 0 < p.inward Q V) :
    p.improves Q V = true ↔ p.real.shapeScale (embed Q) (embed V)-1 <
      Round.demand (Round.score (embed Q)) (p.real.ratio (embed Q) (embed V)) := by
  have hq := (regular_iff Q).mp h
  have hh := Round.score_range hq
  have h₁ := hh.2.lt_of_ne (mt (Round.perfect hq).mp (mt (equilateral_iff Q).mpr hs))
  have h₂ : (↑(1-score Q:ℚ):ℝ) = 1-Round.score (embed Q) := by
    push_cast
    rw [score_cast]
  have hu : 0 < 1-score Q := by
    have hh' : 0 < (↑(1-score Q:ℚ):ℝ) := h₂.symm ▸ sub_pos.mpr h₁
    exact_mod_cast hh'
  have hp : 0 < p.real.shapeRate (embed Q) (embed V) := by
    rw [Masses.shapeRate,← gain_cast]
    exact div_pos (mul_pos p.real.factor_pos (by exact_mod_cast hg))
      (mul_pos (by norm_num) (Round.det_pos hq))
  rw [← p.shapeRate_cast] at hp
  have hl := p.real.light_pos
  rw [← p.light_cast] at hl
  have h₃ : 0 < p.ratio Q V := div_pos (by exact_mod_cast hp)
    (mul_pos (mul_pos (by exact_mod_cast hl) hu) hd)
  simp only [improves,Bool.and_eq_true,decide_eq_true_eq,and_iff_right hd,
    p.insufficient_iff V _ _ hu.le h,demand_formula h₃ hh.1.le hh.2 h₂,p.ratio_cast]

theorem improved_exclusion (hr : p.Remains Q V) (hs : p.improves Q V = true) :
    ¬p.Direct Q V := by
  have hd : 0 < p.inward Q V := of_decide_eq_true ((Bool.and_eq_true _ _).mp hs).1
  have hw := (p.improves_iff hr.1 hr.2.2.1 hr.2.2.2.2.1 hd).mp hs
  rintro ⟨t,H⟩
  exact hw.not_ge (H.demand_test ((regular_iff Q).mp hr.1)
    (mt (equilateral_iff Q).mpr hr.2.2.1)
    (by rw [← p.inward_cast];exact_mod_cast hd))

/-- Keep all earlier definitive answers, applying the stronger test to
the remaining class only. -/
def resolve (Q V : Triple n) : Verdict :=
  if p.classify Q V = .undecided ∧ p.improves Q V = true then .noDirect .shapeSpeed
  else p.classify Q V

theorem resolve_correct (Q V : Triple n) : p.Meaning Q V (p.resolve Q V) := by
  unfold resolve
  split
  next h => exact p.improved_exclusion ((p.undecided_iff Q V).mp h.1) h.2
  exact p.correct Q V

theorem preserves (h : p.classify Q V ≠ .undecided) : p.resolve Q V = p.classify Q V := by
  rw [resolve,ite_eq_right (fun hh => h hh.1)]

theorem remaining_iff (Q V : Triple n) :
    p.resolve Q V = .undecided ↔ p.Remains Q V ∧ p.improves Q V ≠ true := by
  rw [resolve,← p.undecided_iff Q V]
  split
  next h => simp [h.2]
  next h =>
    exact ⟨fun hu => ⟨hu,fun hh => h ⟨hu,hh⟩⟩,And.left⟩

theorem complete_resolve (h : regular Q = true)
    (known : p.radial Q V = true ∨ equalSides Q = true) :
    (p.resolve Q V = .direct ↔ p.Direct Q V) ∧
    ((p.resolve Q V).negative = true ↔ ¬p.Direct Q V) := by
  have hc := p.complete h known
  have hn : p.classify Q V ≠ .undecided := by
    intro hu
    have hh := hc.2.mpr (mt hc.1.mpr (by simp [hu]))
    simp [hu,Verdict.negative] at hh
  rw [p.preserves hn]
  exact hc

end ThreeBody.Exact.Parameters

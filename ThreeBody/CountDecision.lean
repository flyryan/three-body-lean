module

public import ThreeBody.ExactLevels

/-! # A common decision rule for launch counts at a real energy -/
@[expose] public section
open Set Real
namespace ThreeBody.Exact

inductive Count where
  | outsideDomain | zero | one | two | atLeastTwo | undecided
deriving DecidableEq, Repr

/-- The last two flags compare the energy with the two size thresholds. -/
def decideCount (same neg below rest pair many : Bool) : Count :=
  if neg then
    if below then .zero
    else if rest then if same then .one else .zero
    else if same then .two
    else if pair then .two
    else if many then .atLeastTwo
    else .undecided
  else .one

namespace Parameters
open ThreeBody.Sundman
variable {n : ℕ} (p : Parameters) {Q : Triple n} {e : ℝ}

def CountMeaning (Q : Triple n) (b : Space n) (e : ℝ) : Count → Prop
  | .outsideDomain => ¬triangle (embed Q)
  | .zero => p.launches Q b e = ∅
  | .one => ∃ V, p.launches Q b e = {V}
  | .two => ∃ V W, V ≠ W ∧ p.launches Q b e = {V,W}
  | .atLeastTwo => ∃ V W, V ≠ W ∧ V ∈ p.launches Q b e ∧ W ∈ p.launches Q b e
  | .undecided => ¬Uniform.equilateral (embed Q) ∧
      e ∈ Ioo (-p.real.binding (embed Q)) (-(kappa p.real/√(p.real.spread (embed Q))))

theorem empty_below (h : regular Q = true) (b : Space n)
    (hl : e < -p.real.binding (embed Q) ∨
        e ≤ -p.real.binding (embed Q) ∧ ¬Uniform.equilateral (embed Q)) :
    p.launches Q b e = ∅ := by
  let x : Placement (Space n) := ⟨embed Q,(regular_iff Q).mp h⟩
  have hm : e < Placement.leastEnergy p.real x := by
    rcases hl with ht|⟨ht,hn⟩
    · exact ht.trans_le (Placement.lower_bound p.real x)
    exact ht.trans_lt (Placement.strict_lower p.real x hn)
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro V ⟨t,hv,he⟩
  exact hm.not_ge ((Placement.range_iff p.real x b e).mp ⟨t,V,hv,he⟩)

theorem pair_by_size (h : regular Q = true) (b : Space n) (he : e < 0)
    (hs : -e*√(p.real.spread (embed Q)) ≤ 0.82*kappa p.real) :
    ∃ V W, V ≠ W ∧ p.launches Q b e = {V,W} := by
  have hh := hs.trans (mul_le_mul_of_nonneg_right Arc.ratio_range.1.le (kappa_pos p.real).le)
  obtain ⟨s,u,V,W,_,_,_,hne,hall⟩ :=
    exactly_two_negative p.real ((regular_iff Q).mp h) b (neg_pos.mpr he) hh
  rw [neg_neg] at hall
  refine ⟨V,W,hne,?_⟩
  ext U
  simp only [launches,mem_ofPred_eq,hall,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨t,⟨_,h₁⟩|⟨_,h₁⟩⟩
    · exact Or.inl h₁
    exact Or.inr h₁
  rintro (h₁|h₁)
  · exact ⟨s,Or.inl ⟨rfl,h₁⟩⟩
  exact ⟨u,Or.inr ⟨rfl,h₁⟩⟩

theorem count_rule (h : regular Q = true) (b : Space n)
    {neg below rest pair many : Bool}
    (hn : neg = true ↔ e < 0)
    (hb : below = true ↔ e < -p.real.binding (embed Q))
    (hr : rest = true ↔ e = -p.real.binding (embed Q))
    (hp : pair = true ↔ -e*√(p.real.spread (embed Q)) ≤ 0.82*kappa p.real)
    (hm : many = true ↔ -(kappa p.real/√(p.real.spread (embed Q))) ≤ e) :
    p.CountMeaning Q b e (decideCount (equalSides Q) neg below rest pair many) := by
  simp only [decideCount,hn,hb,hr,hp,hm]
  have hq := (regular_iff Q).mp h
  split
  next he =>
    split
    next hl => exact p.empty_below h b (Or.inl hl)
    next hl =>
      split
      next hu =>
        split
        next hs =>
          rw [hu]
          exact p.one_of_unique Q b _ (equilateral_rest p.real hq ((equilateral_iff Q).mp hs) b)
        next hs => exact p.empty_below h b (Or.inr ⟨hu.le,mt (equilateral_iff Q).mpr hs⟩)
      next hu =>
        have ht : -p.real.binding (embed Q) < e := (not_lt.mp hl).lt_of_ne (Ne.symm hu)
        split
        next hs =>
          exact p.two_of_equilateral h hs b ⟨ht,he⟩
        next hs =>
          split
          next hw => exact p.pair_by_size h b he hw
          next =>
            split
            next ha =>
              let x : Placement (Space n) := ⟨embed Q,hq⟩
              obtain ⟨s,t,V,W,_,_,hne,hv,hw,hev,hew⟩ := Placement.two_launches p.real x b
                (show e ∈ Ioo (Placement.leastEnergy p.real x) 0 from
                  ⟨(Placement.strict_upper p.real x (mt (equilateral_iff Q).mpr hs)).trans_le ha,he⟩)
              exact ⟨V,W,hne,⟨s,hv,hev⟩,⟨t,hw,hew⟩⟩
            next ha => exact ⟨mt (equilateral_iff Q).mpr hs,ht,lt_of_not_ge ha⟩
  next he => exact p.one_of_unique Q b e (physical_energy p.real hq b (not_lt.mp he))

end Parameters
end ThreeBody.Exact

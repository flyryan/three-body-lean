module

public import ThreeBody.SpatialGaloisScale
public import ThreeBody.SpaceRarityPairAll

/-! # Degrees and radical obstruction at the physical threshold for order 16 -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Critical
open IntermediateField

variable {q x u : ℝ}

/-- Any real quantity from which the cutoff can be recovered by field
operations inherits its obstruction to construction by complex radicals. -/
theorem no_expression (h : Optimal q x) (hu : ℚ⟮q⟯ ≤ ℚ⟮u⟯) :
    (u : ℂ) ∉ solvableByRad ℚ ℂ := by
  intro he
  let K := IntermediateField.comap (IsScalarTower.toAlgHom ℚ ℝ ℂ) (solvableByRad ℚ ℂ)
  have ha : u ∈ K := he
  have hq : q ∈ K := adjoin_simple_le_iff.mp (hu.trans (adjoin_simple_le_iff.mpr ha))
  exact Mod71.complex_obstruction (contact h) hq

/-- Within the split field only rational numbers can be obtained by radicals. -/
theorem radicals_iff (h : Optimal q x) (hu : u ∈ ℚ⟮x⟯) :
    (u : ℂ) ∈ solvableByRad ℚ ℂ ↔ u ∈ (⊥ : IntermediateField ℚ ℝ) := by
  constructor
  · intro he
    rcases subfields h (adjoin_simple_le_iff.mpr hu) with ha | hb | hc
    · exact adjoin_simple_le_iff.mp ha.le
    · exact (no_expression h hb.ge he).elim
    · exact (no_expression h ((arrangement h).base.trans hc.ge) he).elim
  intro hr
  let K := IntermediateField.comap (IsScalarTower.toAlgHom ℚ ℝ ℂ) (solvableByRad ℚ ℂ)
  have hb : (⊥ : IntermediateField ℚ ℝ) ≤ K := bot_le
  exact (show u ∈ K from hb hr)

/-- For a ratio of rational linear combinations of the masses, the test
reduces to proportionality of the two coefficient triples. -/
theorem Mix.radicals_iff_proportional (h : Optimal q x) {m n : Mix} (hn : n.nonzero) :
    ((m.eval q x / n.eval q x : ℝ) : ℂ) ∈ solvableByRad ℚ ℂ ↔ m.proportional n := by
  have hx := mem_adjoin_simple_self ℚ x
  have hq := adjoin_simple_le_iff.mp (arrangement h).base
  exact (radicals_iff h (div_mem (m.eval_mem hq hx) (n.eval_mem hq hx))).trans
    (Mix.ratio_rat h hn)

/-- A statement about the physical cutoff and the lighter mass share.
No polynomial equation or numerical estimate is assumed. -/
theorem threshold (h : Optimal q x) :
    (IsAlgebraic ℚ q ∧ (minpoly ℚ q).natDegree = 401) ∧
    (IsAlgebraic ℚ x ∧ (minpoly ℚ x).natDegree = 802) ∧
    (q : ℂ) ∉ solvableByRad ℚ ℂ ∧ (x : ℂ) ∉ solvableByRad ℚ ℂ :=
  ⟨Mod71.degree_of_scale (contact h), split_degree h,
   Mod71.complex_obstruction (contact h), no_expression h (arrangement h).base⟩

/-- Existence and the two impossibility results in one theorem. -/
theorem physical_threshold :
    ∃ q x : ℝ, Optimal q x ∧ (minpoly ℚ q).natDegree = 401 ∧
      (minpoly ℚ x).natDegree = 802 ∧
      (q : ℂ) ∉ solvableByRad ℚ ℂ ∧ (x : ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨q,x,h⟩ := optimum
  obtain ⟨⟨_,hq⟩,⟨_,hx⟩,hn⟩ := threshold h
  exact ⟨q,x,h,hq,hx,hn⟩

end Critical
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

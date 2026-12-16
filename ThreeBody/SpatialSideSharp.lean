module

public import ThreeBody.SpatialSideExample

/-! # Why order four fails for every positive mass triple -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}
variable {n : ℕ}

namespace Example

variable {p q : Shape} {d e : ℝ}

lemma Measured.match_rows (h : Measured p d) (u : Measured q e) : Rows 0 p q :=
  ⟨⟨.zero (h.sa.trans u.sa.symm),.zero (h.ha.trans u.ha.symm),.zero (h.va.trans u.va.symm)⟩,
   ⟨.zero (h.sb.trans u.sb.symm),.zero (h.hb.trans u.hb.symm),.zero (h.vb.trans u.vb.symm)⟩,
   ⟨.zero (h.sc.trans u.sc.symm),.zero (h.hc.trans u.hc.symm),.zero (h.vc.trans u.vc.symm)⟩⟩

lemma Measured.level (h : Measured p d) (u : Dynamics T i j k p) : EqualLengths 1 p :=
  ⟨((Same.zero (h.ha.trans h.hb.symm)).scale 2).rise (h.sa.trans h.sb.symm)
      u.first.size u.second.size,
    ((Same.zero (h.hb.trans h.hc.symm)).scale 2).rise (h.sb.trans h.sc.symm)
      u.second.size u.third.size⟩

theorem separate (H : MaximalFlight M points plus D f) (K : MaximalFlight M points minus F g) :
    Observations 4 f g ∧ ¬Observations 5 f g ∧ ¬History D F f g := by
  have hf := dynamics H ordinary
  have hg := dynamics K ordinary
  have h := forward H
  have l := reverse K
  obtain ⟨hs,hu⟩ := sharp hf hg (h.match_rows l) (h.level hf)
    (by rw [h.va,h.vb]; norm_num) (by rw [h.skew,l.skew]; norm_num)
  have hn : ¬Observations 5 f g := fun he => hu (convert_obs hf hg he)
  exact ⟨observe hf hs,hn,fun ht => hn (ht.tests H 5)⟩

/-- The fifth derivative is necessary even with the same starting positions,
for every choice of positive masses and gravitational constant. -/
theorem necessary (M : Masses) :
    ∃ (D F : Set ℝ) (f g : ℝ → Triple3),
      MaximalFlight M points plus D f ∧ MaximalFlight M points minus F g ∧
      Observations 4 f g ∧ ¬Observations 5 f g ∧ ¬History D F f g := by
  obtain ⟨D,f,H⟩ := spatial M points plus ordinary
  obtain ⟨F,g,K⟩ := spatial M points minus ordinary
  exact ⟨D,F,f,g,H,K,separate H K⟩

end Example

end ThreeBody.Space.Sides

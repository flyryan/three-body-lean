module

public import ThreeBody.EnergyFloor

/-! # Which energies permit a direct three-body collapse?

All statements use the physical positions and velocities. Earlier
alignments are excluded. No symmetry or energy-curve convexity is used.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable (M : Masses) (x : Placement E)

namespace Placement

/-- Any time at which the energy is strictly below the requested negative
level separates two solutions. -/
theorem straddle {t e : ℝ} (ht : 0 < t) (he : e < 0) (hlt : energy M x t < e) :
    ∃ s u : ℝ, 0 < s ∧ s < t ∧ t < u ∧ energy M x s = e ∧ energy M x u = e := by
  obtain ⟨l,hl,r,H⟩ := window M x he (size_pos M x)
  have hw := H x le_rfl
  have ht' := hw t ht hlt.le
  have hrl := ht.trans ht'.2
  have ha : e < energy M x l := lt_of_not_ge fun h => (hw l hl h).1.false
  have hb : e < energy M x r := lt_of_not_ge fun h => (hw r hrl h).2.false
  obtain ⟨s,hs,h₁⟩ := intermediate_value_Ioo' ht'.1.le
    ((cont M x).mono (fun _ h => hl.trans_le h.1))
    (show e ∈ Ioo _ _ from ⟨hlt,ha⟩)
  obtain ⟨u,hu,h₂⟩ := intermediate_value_Ioo ht'.2.le
    ((cont M x).mono (fun _ h => ht.trans_le h.1))
    (show e ∈ Ioo _ _ from ⟨hlt,hb⟩)
  exact ⟨s,u,hl.trans hs.1,hs.2,hu.1,h₁,h₂⟩

theorem realize (b : E) {s u e : ℝ} (hs : 0 < s) (hu : s < u)
    (h₁ : energy M x s = e) (h₂ : energy M x u = e) :
    ∃ V W : Bodies E, V ≠ W ∧ Collapse M x.val b s V ∧ Collapse M x.val b u W ∧
      M.energyOf x.val V = e ∧ M.energyOf x.val W = e := by
  obtain ⟨V,hV,_⟩ := physical_time M x.property b hs
  obtain ⟨W,hW,_⟩ := physical_time M x.property b (hs.trans hu)
  refine ⟨V,W,?_,hV,hW,(at_time M hV).symm.trans h₁,(at_time M hW).symm.trans h₂⟩
  intro hv
  subst W
  exact hu.ne (hV.time_unique hW)

/-- Two different velocities at the same energy, one on each side of
a duration attaining the least energy. There could be more than two. -/
theorem two_launches (b : E) {e : ℝ} (he : e ∈ Ioo (leastEnergy M x) 0) :
    ∃ (s u : ℝ) (V W : Bodies E), s < minimizer M x ∧ minimizer M x < u ∧
      V ≠ W ∧ Collapse M x.val b s V ∧ Collapse M x.val b u W ∧
      M.energyOf x.val V = e ∧ M.energyOf x.val W = e := by
  obtain ⟨s,u,hs,hst,htu,h₁,h₂⟩ :=
    straddle M x (minimizes M x).1 he.2 he.1
  obtain ⟨V,W,h⟩ := realize M x b hs (hst.trans htu) h₁ h₂
  exact ⟨s,u,V,W,hst,htu,h⟩

theorem range_iff (b : E) (e : ℝ) :
    (∃ (T : ℝ) (V : Bodies E), Collapse M x.val b T V ∧ M.energyOf x.val V = e) ↔
      leastEnergy M x ≤ e := by
  constructor
  · rintro ⟨T,V,H,rfl⟩
    exact ((minimizes M x).2.2 _ H.due).trans_eq (at_time M H)
  intro h
  rcases le_or_gt 0 e with hp | hn
  · obtain ⟨⟨T,V⟩,H,_⟩ := physical_energy M x.property b hp
    exact ⟨T,V,H⟩
  rcases h.eq_or_lt with he|he
  · obtain ⟨V,hV,_⟩ := physical_time M x.property b (minimizes M x).1
    exact ⟨_,V,hV,(at_time M hV).symm.trans he⟩
  obtain ⟨s,_,V,_,_,_,_,hv,_,he',_⟩ := two_launches M x b ⟨he,hn⟩
  exact ⟨s,V,hv,he'⟩

theorem lower_bound : -M.binding x.val ≤ leastEnergy M x := by
  obtain ⟨V,hV,_⟩ := physical_time M x.property 0 (minimizes M x).1
  obtain ⟨F,hF⟩ := M.exists_euler
  rw [leastEnergy,at_time M hV,Masses.energyOf,M.spread_eq hF]
  linarith only [sq_nonneg ‖(F.project V).1‖,sq_nonneg ‖(F.project V).2‖]

end Placement
end ThreeBody

module

public import ThreeBody.SpatialRibbonUniform

/-! # The full closed speed interval, including release from rest -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- Every common multiplier from minus two to two, with independent
uncertainties in all eighteen coordinates and four physical constants. -/
theorem full (hm : 0 < m) (hr : r ≤ 1/65536) (ok : check m r ws = true)
    (hl : |l| ≤ 2) (h : Inputs (r:ℝ) l M Q V) :
    ∃ D F, MaximalFlight M Q V D F ∧ Result D F (l/2) := by
  obtain ⟨D,F,H⟩ := spatial M Q V (h.ordinary hr)
  have hx : |l/2| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  exact ⟨D,F,H,uniform hm hr ok hx (by rwa [show 2*(l/2) = l by ring]) H⟩

theorem exact_family (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : check m r ws = true) (hx : |x| ≤ 1) :
    ∃ D F, MaximalFlight Seven.masses Seven.initial (Seven.velocities (2*x)) D F ∧
      Icc (0:ℝ) 12 ⊆ D ∧ (∀ t ∈ Icc (0:ℝ) 12, Apart (F t) (1/128)) ∧
      ∃! τ, Record F x τ := by
  have ht : |2*x| ≤ 2 := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  obtain ⟨D,F,H,ha⟩ := full hm hr.2 ok ht (Inputs.exact _ hr.1)
  rw [show 2*x/2 = x by ring] at ha
  exact ⟨D,F,H,ha.domain,fun t h => (ha.separated t h).1,ha.unique⟩

theorem rest (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : check m r ws = true) :
    ∃ D F, MaximalFlight Seven.masses Seven.initial 0 D F ∧ Icc (0:ℝ) 12 ⊆ D ∧
      ∃! τ, Record F 0 τ := by
  obtain ⟨D,F,H,ht,_,hh⟩ := exact_family hm hr ok (x := 0) (by norm_num)
  have hv : Seven.velocities (2*0) = 0 := by
    ext i <;> fin_cases i <;> norm_num [Seven.velocities,Seven.vector]
  rw [hv] at H
  exact ⟨D,F,H,ht,hh⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun

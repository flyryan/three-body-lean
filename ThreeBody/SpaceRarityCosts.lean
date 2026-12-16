module

public import ThreeBody.SpaceRarityProject
public import ThreeBody.SpaceRarityUnique

/-! # Uniform bounds on the exceptional mass ratios -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

open Turning Locator
variable {k r t : ℝ} {M : Masses}

/-- The largest mass divided by the sum of the two others.
The reciprocal offset is proportional to this ratio. -/
def ratio (M : Masses) : ℝ := M.m₁/(M.m₂+M.m₃)

lemma ratio_eq (M : Masses) : ratio M=11/offset M := by
  apply (eq_div_iff (offset_pos M).ne').mpr
  unfold ratio offset weight Masses.total
  have h := M.h₁
  have g := add_pos M.h₂ M.h₃
  field_simp
  ring

def recover (k x : ℝ) : ℝ := by
  classical
  exact if h : ∃ r, 0<r ∧ Room k r x⁻¹ then 11/h.choose else 0

lemma recover_eq (hk : 1<k) (hr : 0<r) (h : Room k r t) :
    recover k t⁻¹=11/r := by
  have he : ∃ u, 0<u ∧ Room k u (t⁻¹)⁻¹ := ⟨r,hr,by rwa [inv_inv]⟩
  rw [recover,dite_eq_left he]
  have hs := he.choose_spec
  rw [offset_unique hk hs.1 hr hs.2 (show Room k r (t⁻¹)⁻¹ by rwa [inv_inv])]

def price (M : Masses) (n : ℕ) : Prop := ∀ m, Suffices M m ↔ n≤m

def costs (k : ℝ) (n : ℕ) (q : ℝ) : Prop :=
  ∃ M : Masses, curvature (heaviest M)=k ∧ ratio (heaviest M)=q ∧ price M n

theorem rise (p : price M 19) :
    let A := heaviest M
    1<curvature A ∧ ∃ t, Room (curvature A) (offset A) t ∧
      minor (curvature A) (offset A) t=0 := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  have hl := (reorder M 18).not.mpr ((p 18).not.mpr (by decide))
  have hu : Suffices (heaviest M) 19 := (reorder M 19).mpr ((p 19).mpr le_rfl)
  rw [first_mass ha hb (by decide) (by decide),not_not,moving_iff] at hl
  rw [first_mass ha hb (by decide) (by decide),last_iff] at hu
  obtain ⟨hk,t,h,he|he⟩ := hl
  · exact (hu ⟨hk,t,h,he⟩).elim
  exact ⟨hk,t,h,he.align⟩

theorem rest (p : price M 20) :
    let A := heaviest M
    1<curvature A ∧ ∃ t, Room (curvature A) (offset A) t ∧
      Locator.residual (curvature A) (offset A) t=0 := by
  obtain ⟨ha,hb⟩ := heaviest_first M
  have hl := (reorder M 19).not.mpr ((p 19).not.mpr (by decide))
  rwa [first_mass ha hb (by decide) (by decide),not_not,last_iff] at hl

theorem nineteen (k : ℝ) : Limits (costs k 19) 44 := by
  by_cases hk : 1<k
  · apply (sweep_limit hk).fold le_rfl (recover k)
    rintro _ ⟨M,rfl,rfl,h⟩
    obtain ⟨_,t,u,e⟩ := rise h
    exact ⟨t⁻¹,⟨_,t,rfl,offset_pos _,u,e⟩,
      (recover_eq hk (offset_pos _) u).trans (ratio_eq _).symm⟩
  refine ⟨∅,by simp,?_⟩
  rintro _ ⟨M,rfl,_,h⟩
  exact (hk (rise h).1).elim

theorem twenty (k : ℝ) : Limits (costs k 20) 66 := by
  by_cases hk : 1<k
  · apply (steady_limit hk).fold le_rfl (recover k)
    rintro _ ⟨M,rfl,rfl,h⟩
    obtain ⟨_,t,u,e⟩ := rest h
    exact ⟨t⁻¹,⟨_,t,rfl,offset_pos _,u,e⟩,
      (recover_eq hk (offset_pos _) u).trans (ratio_eq _).symm⟩
  refine ⟨∅,by simp,?_⟩
  rintro _ ⟨M,rfl,_,h⟩
  exact (hk (rest h).1).elim

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

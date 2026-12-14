module

public import ThreeBody.SpaceNewtonRibbonBand

/-! # Coarse uniform enclosures around the full polynomial predictions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}

/-- Only used to state the component theorem in the same language as
the single-orbit validator. The sharp estimates remain in Listing. -/
def report (R : ℕ) (p : Target) : Report :=
  let r := (1:ℚ)/(R+1)
  ⟨p.label, under R p.time - p.et - r, over R p.time + p.et + r,
    under R p.dist - p.ed - r, over R p.dist + p.ed + r⟩

lemma report_bound {l : Coeff} (hx : |x| ≤ 1) (hy : |y-timeValue R l x| ≤ r₀) :
    y ∈ Ioo ((under R l - r₀ - 1/(R+1):ℚ):ℝ) ((over R l + r₀ + 1/(R+1):ℚ):ℝ) := by
  have hp : 0 < ((1/(R+1):ℚ):ℝ) := by positivity
  rw [Rat.cast_sub,Rat.cast_sub,Rat.cast_add,Rat.cast_add]
  have hh := abs_le.mp hy
  constructor
  · linarith only [hh.1,hp,under_ok R l hx]
  linarith only [hh.2,hp,over_ok R l hx]

theorem Target.Meets.contains (hm : p₀.Meets R F x t) (hx : |x| ≤ 1) :
    (report R p₀).Contains F t :=
  ⟨report_bound hx hm.time,report_bound hx hm.dist⟩

def timesAt (R : ℕ) (ts : List Target) (τ : Fin ts.length → ℝ) :
    Fin (ts.map (report R)).length → ℝ :=
  fun j => τ (Fin.cast (List.length_map (f:=report R)) j)

lemma from_map (j : Fin (ts.map (report R)).length) :
    (ts.map (report R)).get j =
      report R (ts.get (Fin.cast (List.length_map (f:=report R)) j)) := by
  simp

theorem Listing.enumeration {τ : Fin ts.length → ℝ} (he : Listing R F x s z ts τ)
    (hx : |x| ≤ 1) : Enumeration F s z (ts.map (report R)) (timesAt R ts τ) := by
  refine ⟨fun _ _ h => he.strict h,?_,?_⟩
  · intro i
    rw [from_map]
    exact (he.correct _).contains hx
  intro p t
  constructor
  · rintro ⟨ht,hv⟩
    obtain ⟨j,rfl,rfl⟩ := he.complete t (Ioo_subset_Icc_self ht) p hv
    refine ⟨Fin.cast (List.length_map (f:=report R)).symm j,?_,?_⟩
    · rw [from_map,Fin.cast_cast,Fin.cast_refl]; rfl
    rw [timesAt,Fin.cast_cast,Fin.cast_refl]; rfl
  rintro ⟨j,hp,rfl⟩
  rw [from_map] at hp
  rw [←hp]
  exact ⟨he.inside _,(he.correct _).visit⟩

/-- A rational separating grid, independent of the parameter. -/
def divides (R : ℕ) (l : Coeff) (ts : List Target) (T : ℚ)
    (bs : List Band) (c : ℕ → ℚ) : Bool :=
  decide (c 0 = 0 ∧ c ts.length = T ∧
    (∀ j : Fin (ts.length+1), guarded R (c j.val) l bs = true) ∧
    ∀ i : Fin ts.length,
      c i.val ≤ (report R (ts.get i)).left ∧ (report R (ts.get i)).right ≤ c (i.val+1))

end Ribbon

end Newton

end ThreeBody.Space

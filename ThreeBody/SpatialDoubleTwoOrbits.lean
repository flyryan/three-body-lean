module

public import ThreeBody.SpatialDoubleView

/-! # At most two full histories with the same energy and angular momentum magnitude -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {l v z : ℝ}

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}


namespace Double.Trial

variable {x y z : Trial t}

/-- Two numbers cover every possible colliding-pair to third-body
mass ratio. The masses and gravity are not inputs. -/
def TwoRatios (x : Trial t) (n : ℕ) : Prop :=
  ∃ q₁ q₂ : ℝ, ∀ y : Trial t, x.matched y n →
    y.hit ∧ ∀ j : y.View, ratioOf j.mass=q₁ ∨ ratioOf j.mass=q₂

theorem two_ratios (hx : x.hit) : x.TwoRatios 14 := by
  obtain ⟨j⟩ := x.view hx
  by_cases h : ∀ y : Trial t, x.matched y 14 → ∀ k : y.View, ratioOf j.mass=ratioOf k.mass
  · exact ⟨ratioOf j.mass,ratioOf j.mass,fun y hy =>
      ⟨hy.1.hit (by decide) hx,fun k => Or.inl (h y hy k).symm⟩⟩
  push Not at h
  obtain ⟨y,hy,k,hk⟩ := h
  refine ⟨ratioOf j.mass,ratioOf k.mass,?_⟩
  intro z hz
  exact ⟨hz.1.hit (by decide) hx,fun l => (j.compare k hy).either (j.compare l hz) hk⟩

theorem matched.triangle (hy : x.matched y 16) (hz : x.matched z 16) (hx : x.hit) :
    x.same y ∨ x.same z ∨ y.same z := by
  obtain ⟨j⟩ := x.view hx
  obtain ⟨k⟩ := y.view (hy.1.hit (by decide) hx)
  obtain ⟨l⟩ := z.view (hz.1.hit (by decide) hx)
  by_cases he : ratioOf j.mass=ratioOf k.mass
  · exact Or.inl (j.same_ratio k hy he)
  have ha := j.compare k (hy.mono (by decide))
  have hb := j.compare l (hz.mono (by decide))
  rcases ha.either hb he with hm|hm
  · exact Or.inr (Or.inl (j.same_ratio l hz hm.symm))
  exact Or.inr (Or.inr (k.same_ratio l (hy.symm.trans hz) hm.symm))

/-- The second representative may equal the first if the solution
is unique. Both are actual launches matching the observations. -/
def Two (x : Trial t) (n : ℕ) : Prop :=
  ∃ y : Trial t, x.matched y n ∧ ∀ z : Trial t, x.matched z n → x.same z ∨ y.same z

theorem two (hx : x.hit) : x.Two 16 := by
  by_cases h : ∀ z : Trial t, x.matched z 16 → x.same z
  · exact ⟨x,matched.refl x 16,fun z hz => Or.inl (h z hz)⟩
  push Not at h
  obtain ⟨y,hy,h⟩ := h
  exact ⟨y,hy,fun _ hz => (hy.triangle hz hx).resolve_left h⟩

lemma with_one (hx : x.hit) (hm : x.moving) (h : x.agrees y n) (hn : 13≤n)
    (he : y.energy=x.energy ∨ y.spin=x.spin) : x.matched y n := by
  obtain ⟨j⟩ := x.view hx
  obtain ⟨k⟩ := y.view (h.hit (le_trans (by decide : 4≤13) hn) hx)
  exact ⟨h,j.supplied k (h.mono hn) hm he⟩

theorem two_with_one (hx : x.hit) (hm : x.moving) :
    ∃ y : Trial t, x.matched y 16 ∧ ∀ z : Trial t, x.agrees z 16 →
      (z.energy=x.energy ∨ z.spin=x.spin) → x.same z ∨ y.same z := by
  obtain ⟨y,hy,h⟩ := two hx
  exact ⟨y,hy,fun z hz he => h z (with_one hx hm hz (by decide) he)⟩

end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact

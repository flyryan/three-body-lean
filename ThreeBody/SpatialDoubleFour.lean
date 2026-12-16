module

public import ThreeBody.SpatialDoubleSigns

/-! # At most four orbits from one binary with a nonzero slope or one given constant -/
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

variable {x y z : Trial t} {c : Trial t → ℝ}

/-- The optional scalar is the energy or the squared angular momentum.
For a trace of nonzero slope no additional measurement is required,
represented here by the constant zero function. -/
def Covered (x : Trial t) (c : Trial t → ℝ) :=
  (x.moving ∧ c=0) ∨ c=energy ∨ c=spin

def fits (x : Trial t) (c : Trial t → ℝ) (y : Trial t) :=
  x.agrees y 16 ∧ c y=c x

def Four (x : Trial t) (c : Trial t → ℝ) : Prop :=
  ∃ a b d : Trial t, x.fits c a ∧ x.fits c b ∧ x.fits c d ∧
    ∀ y : Trial t, x.fits c y → x.same y ∨ a.same y ∨ b.same y ∨ d.same y

lemma fits.refl (x : Trial t) (c : Trial t → ℝ) : x.fits c x := ⟨x.refl 16,rfl⟩

lemma Covered.closed (h : x.Covered c) (hy : x.fits c y) (hz : y.matched z 16) :
    x.fits c z := by
  refine ⟨hy.1.trans hz.1,Eq.trans ?_ hy.2⟩
  rcases h with ⟨_,rfl⟩|rfl|rfl
  · rfl
  · exact hz.2.1
  exact hz.2.2

lemma Covered.enough (h : x.Covered c) (hx : x.hit) (hy : x.fits c y) (hz : x.fits c z) :
    y.sufficient z := by
  have he := hz.2.trans hy.2.symm
  rcases h with ⟨hm,rfl⟩|rfl|rfl
  · obtain ⟨j⟩ := x.view hx
    obtain ⟨k⟩ := y.view (hy.1.hit (by decide) hx)
    exact Or.inl (j.moves k (hy.1.mono (by decide)) hm)
  · exact Or.inr (Or.inl he)
  exact Or.inr (Or.inr he)

theorem four (hx : x.hit) (h : x.Covered c) : x.Four c := by
  obtain ⟨a,ha,cover⟩ := two hx
  have h₀ := fits.refl x c
  have h₁ := h.closed h₀ ha
  by_cases hh : ∀ y, x.fits c y → x.matched y 16
  · exact ⟨a,x,x,h₁,h₀,h₀,fun y hy => (cover y (hh y hy)).imp_right Or.inl⟩
  push Not at hh
  obtain ⟨b,hb,hb'⟩ := hh
  have hc := hb.1.hit (by decide) hx
  obtain ⟨d,hd,other⟩ := two hc
  refine ⟨a,b,d,h₁,hb,h.closed hb hd,?_⟩
  intro y hy
  by_cases he : x.matched y 16
  · exact (cover y he).imp_right Or.inl
  obtain ⟨j⟩ := x.view hx
  obtain ⟨k⟩ := b.view hc
  obtain ⟨l⟩ := y.view (hy.1.hit (by decide) hx)
  have hm := same_sign j k l hb.1 hy.1 (h.enough hx h₀ hb) (h.enough hx h₀ hy)
    (h.enough hx hb hy) hb' he
  exact Or.inr (Or.inr (other y hm))

theorem four_free (hx : x.hit) (hm : x.moving) : x.Four 0 :=
  four hx (Or.inl ⟨hm,rfl⟩)

theorem four_energy (hx : x.hit) : x.Four energy :=
  four hx (Or.inr (Or.inl rfl))

theorem four_spin (hx : x.hit) : x.Four spin :=
  four hx (Or.inr (Or.inr rfl))

end Double.Trial

end ThreeBody.Space.Tidal.LongRange.Impact

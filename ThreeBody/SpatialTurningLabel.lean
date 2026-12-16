module

public import ThreeBody.SpatialTurningList

/-! # A shared label and order sixteen identify the same physical orbit -/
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
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)

open Turning
namespace Counts

variable {J : Coeff} {j : Data} {X Y Z : Trial t} {b : ℝ × ℝ × ℝ}

def label (X : Trial t) (b : ℝ × ℝ × ℝ) : Prop :=
  ∃ (v : X.View) (i : Data), Describes v i ∧ signatureOf i=b

lemma labeled (hX : X.hit) : ∃ b, label X b := by
  obtain ⟨j⟩ := X.view hX
  obtain ⟨i,h⟩ := describe j
  exact ⟨_,j,i,h,rfl⟩

lemma constraints (ha : X.agrees Y n) (hn : 14≤n)
    {v : Y.View} (h : Describes v i) : Reads (Sweep.readings X.size t) i := by
  have he (k : ℕ) (hk : k≤14) : Sweep.readings X.size t k=i.coefficient k :=
    ((term_jet _ _ _ _ _).mp ha k (hk.trans hn)).trans (h.reads k (by omega))
  exact ⟨h.possible, he 0 (by decide), he 3 (by decide), he 4 (by decide),
    he 6 (by decide), he 8 (by decide), he 10 (by decide), he 12 (by decide),
    he 14 (by decide)⟩

lemma included (ha : X.agrees Y n) (hn : 14≤n) (hy : label Y b) :
    Admitted (Sweep.readings X.size t) b := by
  obtain ⟨_,i,h,e⟩ := hy
  exact ⟨i,constraints ha hn h,e⟩

lemma prescribed (ha : X.agrees Y n) (hn : 14≤n) (hy : label Y b) :
    conservation (Sweep.readings X.size t) b=(Y.energy,Y.spin) := by
  obtain ⟨_,i,h,rfl⟩ := hy
  rw [(constraints ha hn h).conservation,h.signed,h.square]

lemma same_ratio {v : Y.View} {w : Z.View}
    (hy : Describes v i) (hz : Describes w j)
    (hs : signatureOf i=signatureOf j) : ratioOf v.mass=ratioOf w.mass := by
  obtain ⟨_,_,m⟩ := hy.units
  obtain ⟨_,_,l⟩ := hz.units
  have hh : i.h=j.h := congrArg (fun z => z.2.2) hs
  have hg : i.g=j.g := congrArg (fun z => z.2.1) hs
  have ht := l.ratio
  rw [←hh,←hg] at ht
  exact add_left_cancel (mul_left_cancel₀ hy.possible.single.ne' (m.ratio.trans ht.symm))

/-- The first sixteen orders resolve the remaining spatial geometry
as soon as the two strengths and the signed parameter are fixed. -/
theorem unique (ha : X.agrees Y n) (hb : X.agrees Z n) (hn : 16≤n)
    (hy : label Y b) (hz : label Z b) : Y.same Z := by
  have hc := (prescribed hb (by omega) hz).symm.trans (prescribed ha (by omega) hy)
  obtain ⟨v,i,hv,he⟩ := hy
  obtain ⟨w,j,hw,hf⟩ := hz
  exact v.same_ratio w ⟨(ha.symm.trans hb).mono hn,congrArg Prod.fst hc,congrArg Prod.snd hc⟩
    (same_ratio hv hw (he.trans hf.symm))

/-- Eight measurements suffice for a finite list of possible pairs
of energy and squared angular momentum. -/
theorem integrals (hX : X.hit) :
    Limits (fun z : ℝ × ℝ => ∃ Y, X.agrees Y 14 ∧ (Y.energy,Y.spin)=z) 120 := by
  refine (list (J:=Sweep.readings X.size t)).fold le_rfl
    (conservation (Sweep.readings X.size t)) ?_
  rintro _ ⟨Y,h,rfl⟩
  obtain ⟨b,hb⟩ := labeled (h.hit (by decide) hX)
  exact ⟨b,included h le_rfl hb,prescribed h le_rfl hb⟩

end Counts
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

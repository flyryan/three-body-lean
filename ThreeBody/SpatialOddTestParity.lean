module

public import ThreeBody.SpatialOddTestObserve

/-! # The reflection law for coefficients at every order -/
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


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


/-- Use actual motions and the order-sixteen uniqueness theorem at
fixed energy to lift the low-order sign checks to the full series. -/
theorem reflection (hi : Possible i) (n : ℕ) :
    record (opposite i) n=(-1)^n*record i n := by
  obtain ⟨M,R,l,_,hL,h⟩ := hi.provide (one_pos : (0:ℝ)<1)
  obtain ⟨t,P,V,D,f,j⟩ := h.exists
  obtain ⟨r,⟨_,_,Q,W,A,B,g,h,k⟩,⟨P',V',F,f',j'⟩⟩ :=
    ((observe j.run.maximal j.run.sight.here).and
      (Resolution.at_scale (possible hi) (scale hL))).exists
  have he : (Relabel.reverse M).energyOf (Relabel.flip Q) (Relabel.flip W)=
      (Relabel.reverse M).energyOf P' V' := by
    rw [Transpose.energy,k.energy',j.run.total,j'.run.total]
    rfl
  have hh : inertiaAt (Relabel.reverse M) (Transpose.swap h)=inertiaAt M h :=
    funext fun _ => Transpose.spread M _
  have heq (m : ℕ) : term (chart (inertiaAt (Relabel.reverse M) (Transpose.swap h)) r) m =
      (-1)^m*record i m := by
    rw [hh,k.right_row j.run.maximal j.run.sight.here]
    exact congrArg _ (j.whole.reads m)
  have hk : Jet 16 (inertiaAt (Relabel.reverse M) f') r
      (inertiaAt (Relabel.reverse M) (Transpose.swap h)) r := by
    rw [term_jet]
    intro m hm
    rw [heq]
    have h₀ : m≤20 := by omega
    exact (j'.whole.reads m).trans ((possible hi).low h₀ |>.trans
      ((checked i hm).trans (congrArg _ (hi.low h₀).symm)))
  have hl := (k.future r (by simpa using j.run.sight.here)).1
  have K := Transpose.maximal k.second
  have ho := (sixteen_orbit j'.run.maximal K he j'.run.sight.here j'.hit).mp ⟨hl,hk⟩
  have hm := (chart_record (ho.record j'.run.maximal K) j'.run.maximal j'.run.sight.here n).2
  exact (j'.whole.reads n).symm.trans (((term_jet _ _ _ _ _).mp hm n le_rfl).trans (heq n))

lemma odd (hi : Possible i) (hn : n%2=1) : record (opposite i) n= -record i n := by
  rw [reflection hi,(Nat.odd_iff.mpr hn).neg_one_pow,neg_one_mul]

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

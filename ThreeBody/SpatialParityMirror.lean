module

public import ThreeBody.SpatialSampleFive
public import ThreeBody.SpatialOddTestObserve

/-! # Negating velocity reverses the series with no change in the masses -/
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


namespace Parity
open Weighed
open Many (Units Realizes empty)
variable {X Y : Trial t} {j : Data} {m : ℕ} {K T₀ ε ρ z' y₀ : ℝ} {u₀ : Units M}

def turn (i : Data) := {i with p := -i.p, y := -i.y}

lemma turn_possible (hi : Possible i) : Possible (turn i) :=
  ⟨hi.size,hi.cusp,hi.single,hi.apart,hi.balance,hi.gravity,hi.cosine,
    by simpa [turn] using hi.speed,by
      have he : -i.y- -i.p*i.z= -(i.y-i.p*i.z) := by ring
      simp only [turn,he,neg_sq]; exact hi.gram⟩

lemma turned (h : ScaleFor i M R ℓ) : ScaleFor (turn i) M R ℓ :=
  ⟨h.far,h.close,h.weight,h.cusp,h.full,h.single,h.cube,h.shift,h.mix⟩

set_option maxHeartbeats 1200000 in
lemma low (i : Data) (hn : n≤16) :
    (turn i).coefficient n=(-1)^n*i.coefficient n := by
  interval_cases n <;>
    simp only [Data.coefficient,turn,Data.c0,Data.c1,Data.c2,Data.c3,Data.c4,
      Data.c5,Data.c6,Data.c7,Data.c8,Data.c9,Data.c10,Data.c11,Data.c12,Data.c13,
      Data.c14,Data.c15,Data.c16,second,third,fourth] <;> ring

theorem backward (hi : Possible i) (n : ℕ) : record (turn i) n=(-1)^n*record i n := by
  obtain ⟨M,R,l,_,hL,h⟩ := hi.provide (one_pos : (0:ℝ)<1)
  obtain ⟨t,P,V,D,f,j⟩ := h.exists
  obtain ⟨r,⟨_,_,Q,W,A,B,g,h,k⟩,⟨P',V',F,f',j'⟩⟩ :=
    ((OddTest.observe j.run.maximal j.run.sight.here).and
      (Resolution.at_scale (turn_possible hi) (turned hL))).exists
  have he : M.energyOf Q W=M.energyOf P' V' := by
    rw [k.energy',j.run.total,j'.run.total]
    rfl
  have heq (m : ℕ) : term (chart (inertiaAt M h) r) m=(-1)^m*record i m := by
    rw [k.right_row j.run.maximal j.run.sight.here]
    exact congrArg _ (j.whole.reads m)
  have hk : Jet 16 (inertiaAt M f') r (inertiaAt M h) r := by
    rw [term_jet]
    intro m hm
    rw [heq]
    have h₀ : m≤20 := by omega
    exact (j'.whole.reads m).trans ((turn_possible hi).low h₀ |>.trans
      ((low i hm).trans (congrArg _ (hi.low h₀).symm)))
  have hl := (k.future r (by simpa using j.run.sight.here)).1
  have ho := (sixteen_orbit j'.run.maximal k.second he j'.run.sight.here j'.hit).mp ⟨hl,hk⟩
  have hm := (chart_record (ho.record j'.run.maximal k.second)
    j'.run.maximal j'.run.sight.here n).2
  exact (j'.whole.reads n).symm.trans (((term_jet _ _ _ _ _).mp hm n le_rfl).trans (heq n))

end Parity
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

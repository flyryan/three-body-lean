module

public import ThreeBody.SpatialWeighedLower

/-! # Scaling a common observation date while retaining all supplied information -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {l : ℝ}

/-- The energy and squared angular momentum scale in opposite ways. -/
def scale (u₀ : Prior) (l : ℝ) : Prior :=
  ⟨u₀.energy.map (fun x => l^2*x),u₀.spin.map (fun y => (l⁻¹)^2*y)⟩

lemma same_zero (u₀ : Prior) (hl : 0<l) :
    (u₀.scale l).spin=some 0 ↔ u₀.spin=some 0 := by
  cases h : u₀.spin <;> simp [scale,h,hl.ne']

lemma rows_scale (u₀ : Prior) (hl : 0<l) : (u₀.scale l).rows=u₀.rows := by
  rcases u₀ with ⟨_|e,_|s⟩ <;> simp [rows,scale,hl.ne']

lemma holds_scale (h : u₀.holds e S) (l : ℝ) :
    (u₀.scale l).holds (l^2*e) ((l⁻¹)^2*S) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
    rw [h.1 _ hy]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hx
  rw [h.2 _ hy]

lemma Eligible.adjust (h : u₀.Eligible M X) (hl : 0<l) (hs : 0<s) (ht : l^3*s=t) :
    ∃ Y : Trial s, (u₀.scale l).Eligible M Y ∧
      Parameters.signal Y=Similarity.change l (Parameters.signal X) := by
  obtain ⟨hm,hx,hp,hg⟩ := h
  have he := holds_scale hp l
  by_cases hz : u₀.spin=some 0
  · obtain ⟨Y,ha,hb,hE,hS,hy⟩ := Dates.longer hl hs ht hx
    exact ⟨Y,⟨ha.trans hm,hb,by rwa [hE,hS],
      fun hn => (hn ((same_zero u₀ hl).mpr hz)).elim⟩,hy⟩
  obtain ⟨hd,hf⟩ := hg hz
  have hi : Similarity.Eligible M.G X :=
    ⟨congrArg Masses.G hm,hd,hx.1,hx.2.1,hf,fun _ hu => (hx.2.2 _ hu).2⟩
  obtain ⟨Y,⟨_,h₀,h₁,h₂,h₃,h₄⟩,ha,hE,hS,hy⟩ := Similarity.adjust hl hs ht hi
  exact ⟨Y,⟨ha.trans hm,⟨h₁,h₂,fun v hv =>
    ⟨by rw [h₀];exact mem_univ _,h₄ v hv⟩⟩,
    by rwa [hE,hS],fun _ => ⟨h₀,h₃⟩⟩,hy⟩

def pull (l : ℝ) (F₀ : Sensor) : Sensor := fun p J => F₀ p (Similarity.change l J)

lemma order_pull (p : List ℝ → ℕ) :
    u₀.Smoothly M ℓ (pull l (query p)) := by
  intro past x hx
  exact contDiffAt_const.mul (reading hx (p past))

theorem rescale (hl : 0<l) (hs : 0<s) (ht : l^3*s=t)
    (h : u₀.Ambiguous M t (pull l F₀) m) : (u₀.scale l).Ambiguous M s F₀ m := by
  obtain ⟨k,hk,out,c,d,hcd,h₀⟩ := h
  have hw := Similarity.positive hl k
  refine ⟨k,by rwa [rows_scale _ hl],out,
    Similarity.weight l k*c,Similarity.weight l k*d,mul_lt_mul_of_pos_left hcd hw,?_⟩
  rintro v ⟨hv,hv'⟩
  obtain ⟨X,hx,ha,hj⟩ := h₀ (v/Similarity.weight l k)
    ⟨(le_div_iff₀ hw).mpr (by rwa [mul_comm]),(div_le_iff₀ hw).mpr (by rwa [mul_comm])⟩
  obtain ⟨Y,hY,hy⟩ := hx.adjust hl hs ht
  refine ⟨Y,hY,?_,?_⟩
  · rw [hy]
    exact (MeasurementDimension.pullback F₀ (Similarity.change l) (Parameters.signal X) [] m).symm.trans ha
  rw [hy,Similarity.change,hj,mul_div_cancel₀ _ hw.ne']

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

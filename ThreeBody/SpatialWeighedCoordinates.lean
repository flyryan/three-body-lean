module

public import ThreeBody.SpatialWeighedDomain

/-! # Independent coordinates at fixed masses, with optional constants of motion -/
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

variable {x₀ y₀ : u₀.Point}

lemma known (hl : 0<ℓ) (hx : x₀∈u₀.region M) :
    u₀.holds (Lift.energy (u₀.datum M ℓ x₀)) (Lift.spin (u₀.datum M ℓ x₀)) := by
  constructor
  · intro v hv
    simp only [Lift.energy,datum,shape,hv]
    have hh := inner_pos M
    field_simp
    ring
  intro v hv
  have h := positive hx
  simp only [Lift.spin,datum,speed,hv,add_sub_cancel_left]
  field_simp

lemma coordinates (ha : u₀.readX x₀ 0=u₀.readX y₀ 0)
    (hb : u₀.readX x₀ 1=u₀.readX y₀ 1) (hc : u₀.readX x₀ 2=u₀.readX y₀ 2)
    (hd : u₀.spin ≠ some 0 → u₀.readX x₀ 3=u₀.readX y₀ 3)
    (he : u₀.spin=none → u₀.readX x₀ 4=u₀.readX y₀ 4)
    (hf : u₀.energy=none → u₀.readX x₀ (u₀.rows.length-1)=u₀.readX y₀ (u₀.rows.length-1)) :
    x₀=y₀ := by
  have hk : ∀ k<u₀.rows.length, u₀.readX x₀ k=u₀.readX y₀ k := by
    intro k h
    rcases u₀ with ⟨_|e,_|s⟩
    all_goals simp [rows] at h hd he hf
    all_goals try split at h <;> simp_all
    all_goals interval_cases k <;> assumption
  funext k
  simpa [readX,k.isLt] using hk k.val k.isLt

lemma injective (hx : x₀∈u₀.region M) (hy : y₀∈u₀.region M)
    (he : u₀.datum M ℓ x₀=u₀.datum M ℓ y₀) : x₀=y₀ := by
  simp only [datum,Data.mk.injEq] at he
  obtain ⟨h₀,_,hz,hp,h₁,h₂,h₃,_⟩ := he
  have ha := (sq_eq_sq₀ hx.1.le hy.1.le).mp
    (mul_left_cancel₀ (outer_pos M).ne' h₀)
  rw [hp,hz] at h₁
  rw [hp] at h₂
  refine coordinates ha hp hz (fun h => ?_) (fun h => ?_) (fun h => ?_)
  · simpa [lateral,h] using h₁
  · simpa [speed,h] using h₂
  simpa [shape,h] using h₃

lemma lengths (u₀ : Prior) :
    3≤u₀.rows.length ∧ (u₀.spin=none → 5≤u₀.rows.length) := by
  rcases u₀ with ⟨_|e,_|s⟩ <;> simp [rows] <;> split <;> simp_all

theorem inhabited (M : Masses) (hv : u₀.Valid) : (u₀.region M).Nonempty := by
  let x : u₀.Point := fun n => if n.val=0 ∨ n.val=4 then 1 else 0
  have h := u₀.lengths
  have h₀ : u₀.readX x 0=1 := by simp [readX,x,show 0<u₀.rows.length by omega]
  have h₂ : u₀.readX x 2=0 := by simp [readX,x,show 2<u₀.rows.length by omega]
  have h₃ : u₀.lateral x=0 := by simp [lateral,readX,x]
  refine ⟨x,by rw [h₀]; norm_num,by rw [h₂];norm_num,?_⟩
  by_cases hs : u₀.spin=some 0
  · exact Or.inl hs
  right
  simp only [h₃,h₂,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sub_zero,one_mul]
  cases hm : u₀.spin with
  | none =>
    have h₄ := h.2 hm
    simp [speed,hm,readX,x,show 4<u₀.rows.length by omega]
  | some v =>
    have hh : 0<v := lt_of_le_of_ne (hv v hm) (by rintro rfl;contradiction)
    simp only [speed,hm,size,h₀]
    have := outer_pos M
    positivity

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact

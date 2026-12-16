module

public import ThreeBody.SpatialCongruenceWeights

/-! # The scaling preserves both lifetime and physical binary continuation -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

variable {s : ℝ} {N L : Masses}

namespace Scale

lemma scale_deriv (s : ℝ) (hv : HasDerivAt f V t) :
    HasDerivAt (fun u => s • f u) (s • V) t := hv.const_smul s

lemma regular_iff (hs : 0 < s) (P : Triple3) :
    Sundman.ordinary (s • P) ↔ Sundman.ordinary P := by
  simp only [ordinary_edges,triple,←smul_sub,smul_ne_zero_iff,ne_eq,hs.ne',not_false_eq_true,true_and]

lemma unit (hs : 0 < s) (x : E) : unitEdge (s • x) = unitEdge x := by
  rw [unitEdge,unitEdge,norm_smul,Real.norm_eq_abs,abs_of_pos hs,smul_smul,
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ hs.ne',mul_one]

lemma contact (hs : 0 < s) {p q : ℝ → E} (h : Crossing p q t) :
    Crossing (fun u => s • p u) (fun u => s • q u) t := by
  obtain ⟨hh,d,hd,he⟩ := h
  exact ⟨hh.const_smul s,d,hd,by simpa only [unit hs] using he⟩

variable (h : Scale s M N)
include h

lemma regular (A : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (s • f t)) :
    N.energyOf (s • f t) (deriv (fun u => s • f u) t) = e ∧
    DifferentiableAt ℝ (fun u => s • f u) t ∧
    HasDerivAt (deriv (fun u => s • f u)) (N.accel (s • f t)) t := by
  have hj := (regular_iff h.pos _).mp ho
  have hg := A.laws t ht
  obtain ⟨he,hd,ha⟩ := hg.regular hj
  have hh := scale_deriv s hd.hasDerivAt
  refine ⟨by rw [hh.deriv,h.energy,he],hh.differentiableAt,?_⟩
  rw [h.acceleration]
  apply (scale_deriv s ha).congr_of_eventuallyEq
  filter_upwards [A.near ht,Sundman.ordinary_near hg.cont hj] with u hu hv
  exact (scale_deriv s (hu.regular hv).2.1.hasDerivAt).deriv

/-- Length times s, each mass divided by s², gravity times s⁵.
Neither time nor the regularization rule is changed. -/
theorem flight (A : Flight M e D f) : Flight N e D (fun u => s • f u) := by
  refine ⟨A.isOpen,A.interval,A.origin,?_⟩
  intro t ht
  have hx := A.laws t ht
  refine ⟨by rw [h.spread];exact hx.apart, hx.cont.const_smul s,?_,h.regular A ht,?_,?_,?_⟩
  · simp only [h.center]
    exact hx.center.const_smul s
  all_goals
    simp only [triple,←smul_sub,smul_right_inj h.pos.ne']
    intro he
  · exact contact h.pos (hx.first he)
  · exact contact h.pos (hx.second he)
  exact contact h.pos (hx.last he)

theorem maximal (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    ∃ g, MaximalFlight N (s • P) (s • V) D g ∧ ∀ t ∈ D, g t = s • f t := by
  obtain ⟨F,g,K⟩ := spatial N _ (s • V) ((regular_iff h.pos P).mpr ho)
  obtain ⟨hf,he⟩ := K.longest _ _ _ (h.flight H.flight) (by rw [H.position])
    (scale_deriv s H.velocity)
  have hv := scale_deriv s⁻¹ K.velocity
  rw [inv_smul_smul₀ h.pos.ne'] at hv
  have hk := (H.longest _ _ _ (h.symm.flight K.flight)
    (by rw [K.position,inv_smul_smul₀ h.pos.ne']) hv).1
  obtain rfl := Subset.antisymm hf hk
  exact ⟨g,K,fun _ ht => he ht⟩

end Scale

end ThreeBody.Space.Congruence

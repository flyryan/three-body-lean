/-!
## Two coefficients suffice for bounded pairs

The exterior squared radius approximates inertia up to a bounded term.
Its second derivative, unlike that of inertia, is regular at all late dates.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Tail

structure Model (p : Scalar) (a b : ℝ) : Prop where
  grows : Tendsto (fun t => Real.sqrt (p t)) atTop atTop
  slope : Tendsto (fun t => Real.sqrt (p t)/t) atTop (𝓝 a)
  first : Tendsto (fun t => deriv p t / 2 / Real.sqrt (p t)) atTop (𝓝 a)
  outer : ∃ S V W : Scalar, ∃ C : ℝ,
    (∀ᶠ t in atTop, 0 ≤ p t-S t ∧ p t-S t ≤ C ∧ HasDerivAt S (2*V t) t ∧ HasDerivAt V (W t) t) ∧
    Tendsto (fun t => Real.sqrt (p t)*(W t-a^2)) atTop (𝓝 b)

end ThreeBody.Space.Tail

namespace ThreeBody.Space.Binary.Path
open Tail

def outward (P : Path) (t : ℝ) := ⟪P.Y t,P.w t⟫ / P.ρ t
def radialForce (P : Path) (t : ℝ) :=
  (P.sweep t / P.ρ t + P.ρ t * ⟪P.Y t,P.Q t⟫) / (P.ρ t)^2

variable {P : Path} {t : ℝ}

lemma Around.radius (h : P.Around t) (hr : 0 < P.ρ t) :
    HasDerivAt P.ρ (P.outward t) t := by
  simpa only [outward,ρ,div_eq_inv_mul] using!
    length_rate h.y (norm_pos_iff.mp hr)

lemma Around.speed (h : P.Around t) (hr : 0 < P.ρ t) :
    HasDerivAt P.outward (P.radialForce t) t := by
  convert! (h.y.inner ℝ h.w).div (h.radius hr) hr.ne' using 1
  rw [real_inner_self_eq_norm_sq]
  unfold radialForce sweep outward
  field_simp
  ring

lemma Close.radial (h : P.Close) :
    ∃ a, 0 ≤ a ∧ Tendsto P.outward atTop (𝓝 a) ∧
      Tendsto (fun t => P.ρ t*(P.outward t^2-a^2)) atTop (𝓝 (2*P.κ)) ∧
      Tendsto (fun t => P.ρ t^2 * P.radialForce t) atTop (𝓝 (-P.κ)) := by
  obtain ⟨C,hC⟩ := h.tangential
  have slope := (negligible h.far hC).add h.pull
  rw [zero_add] at slope
  have eq : Tendsto (fun t => P.ρ t^2 * P.radialForce t) atTop (𝓝 (-P.κ)) := by
    apply slope.congr'
    filter_upwards [h.pos] with t ht
    unfold radialForce
    field_simp
  obtain ⟨a,ha,lim,diff⟩ := Tail.radial P.κ_pos h.far
    ((h.laws.and h.pos).mono fun _ ht => ht.1.radius ht.2)
    ((h.laws.and h.pos).mono fun _ ht => ht.1.speed ht.2) eq
  exact ⟨a,ha,lim,diff,eq⟩

lemma Around.inertia (h : P.Around t) : HasDerivAt P.I (2*P.J t) t := by
  obtain ⟨_,h⟩ := h
  exact h.dI

lemma Close.first (h : P.Close) {a : ℝ} (ha : Tendsto P.outward atTop (𝓝 a)) :
    Tendsto (fun t => deriv P.I t / 2 / P.size t) atTop (𝓝 (Real.sqrt P.ν * a)) := by
  obtain ⟨C,hC⟩ := h.radial_product
  have hn := Real.sqrt_pos.mpr P.ν_pos
  have l := (((negligible h.far hC).const_mul P.μ).add (ha.const_mul P.ν)).div h.scale hn.ne'
  rw [mul_zero,zero_add,show P.ν*a/Real.sqrt P.ν=Real.sqrt P.ν*a by
    rw [div_eq_iff hn.ne',mul_right_comm,Real.mul_self_sqrt P.ν_pos.le]] at l
  apply l.congr'
  filter_upwards [h.pos,h.laws] with t ht w
  rw [w.inertia.deriv]
  unfold J outward
  rw [Pi.div_apply,div_div_eq_mul_div]
  congr 1
  field_simp

theorem Close.model (h : P.Close) :
    ∃ a, Model P.I a (P.κ * P.ν * Real.sqrt P.ν) := by
  obtain ⟨v,_,l,k,u⟩ := h.radial
  obtain ⟨B,_,r⟩ := h.tight
  have slope := Tail.slope ((h.laws.and h.pos).mono fun _ z => z.1.radius z.2) l
  have hn := Real.sqrt_pos.mpr P.ν_pos
  refine ⟨Real.sqrt P.ν * v,comparable h.far hn h.scale,?_,h.first l,?_⟩
  · apply (h.scale.mul slope).congr'
    filter_upwards [h.pos] with t ht
    change P.size t / _ * _ = P.size t / t
    rw [← mul_div_assoc,div_mul_cancel₀ _ ht.ne']
  refine ⟨fun t => P.ν * (P.ρ t)^2,
    fun t => P.ν * P.ρ t * P.outward t,
    fun t => P.ν * (P.outward t^2 + P.ρ t * P.radialForce t), P.μ * B^2,?_,?_⟩
  · filter_upwards [h.laws,h.pos,r] with t o ht hl
    have eq : P.I t - P.ν * (P.ρ t)^2 = P.μ * P.r t^2 := add_sub_cancel_right _ _
    rw [eq]
    have d := o.radius ht
    refine ⟨mul_nonneg P.μ_pos.le (sq_nonneg _),mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hl 2) P.μ_pos.le,?_,?_⟩
    · convert! (d.pow 2).const_mul P.ν using 1
      ring
    convert! ((d.const_mul P.ν).mul (o.speed ht)) using 1
    ring
  have limit := (h.scale.mul ((k.add u).const_mul P.ν))
  rw [show Real.sqrt P.ν*(P.ν*(2*P.κ + -P.κ))=P.κ*P.ν*Real.sqrt P.ν by ring] at limit
  apply limit.congr'
  filter_upwards [h.pos] with t ht
  rw [mul_pow (Real.sqrt _),Real.sq_sqrt P.ν_pos.le]
  change _ = P.size t * _
  field_simp
  ring

end ThreeBody.Space.Binary.Path
end
end

module

public import Harbor.Duo

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable (p : Duo c z w g f)
include p

lemma Duo.rad : ∀ᶠ t in atTop,HasDerivAt (radius z) (radial z w t) t := by
  filter_upwards [p.pos,p.law] with t h e
  exact radial_at e.1 h

lemma Duo.work :
    ∀ᶠ t in atTop,HasDerivAt (energy w (radius z) c) (2*(w t ⬝ᵥ f t)) t := by
  filter_upwards [p.rad,p.pos,p.law,p.gravity] with t d k a b
  convert (pairing a.2 a.2).sub ((hasDerivAt_const t (2*c)).div d k.ne') using 1
  · rfl
  rw [b,dotProduct_comm _ (w t),dotProduct_add,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (w t) (z t),radial]
  field_simp
  ring

lemma Duo.virial : ∀ᶠ t in atTop,HasDerivAt (fun t=>z t ⬝ᵥ w t)
    (energy w (radius z) c t + c/radius z t + z t ⬝ᵥ f t) t := by
  filter_upwards [p.pos,p.law,p.gravity] with t d a b
  convert pairing a.1 a.2 using 1
  rw [b,dotProduct_add,dotProduct_smul,smul_eq_mul,←radius_sq z t,energy]
  field_simp
  ring

lemma Duo.square : ∀ᶠ t in atTop,HasDerivAt (fun t=>radius z t^2)
    (2*(z t ⬝ᵥ w t)) t := by
  filter_upwards [p.law] with t e
  simp_rw [radius_sq]
  simpa only [dotProduct_comm (w t) (z t),←two_mul] using pairing e.1 e.1

lemma Duo.unit : ∀ᶠ t in atTop, radius z t≤t := by
  filter_upwards [p.little.eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop (0:ℝ)] with t e h
  exact (div_le_iff₀ h).mp e.le |>.trans (by rw [one_mul])

lemma Duo.positive : ∀ᶠ t in atTop,0< radius z t ∧ 1 ≤ t ∧ radius z t≤t :=
  p.pos.and ((eventually_ge_atTop (1:ℝ)).and p.unit)

end Harbor

import PlaceLocal

/-! The directed base is locally constant on a straight displacement along a parallel velocity. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}

open Filter Topology


lemma lengthScale (b : B t y=a • B t x) (n : 0<a) :
    RealPhase.dist y t=a*dist x t := by
  have c : (edgeAt y t ⋆₃ edgeAt y t)=a^2*(edgeAt x t ⋆₃ edgeAt x t) := by
    rw [←Axial.edge,←Axial.edge]
    change B t y ⋆₃ B t y=(_ : ℝ)*(B t x ⋆₃ B t x)
    rw [b,mul_dot,dot_mul,pow_two,mul_assoc]
  rw [RealPhase.dist,c,Real.sqrt_mul (_root_.sq_nonneg a),Real.sqrt_sq n.le];rfl

lemma sameBearing (b : B t y=a • B t x) (n : 0<a) : bearing t y=bearing t x := by
  rw [bearing,bearing,lengthScale b n,b,normed,smul_smul,mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ n.ne',mul_one];rfl

lemma nearSign (x : ℝ) : ∀ᶠ a : ℝ in 𝓝 0, 0<1+a*x := by
  have d : ContinuousAt (fun a : ℝ => 1+a*x) 0 :=
    continuousAt_const.add ((continuousAt_id' _).mul continuousAt_const)
  exact continuousAt_const.eventually_lt d (by simp)

lemma nearBearing (i : m.Valid r) (b : B t r.1.pair ×₃ B t r.2.pair=0) :
    ∀ᶠ a : ℝ in 𝓝 0, bearing t (r.1.pair+a • r.2.pair)=bearing t r.1.pair := by
  obtain ⟨z,k⟩ := tilt_real (base_ne i t) b
  filter_upwards [nearSign z] with a l
  apply sameBearing _ l
  have e : B t (r.1.pair+a • r.2.pair)=B t r.1.pair+a • B t r.2.pair :=
    (Axial.add t false _ _).trans (congrArg (_+·) (Axial.scale a t false _))
  rw [e,k,smul_smul,add_smul,one_smul]

end
end Three.Place

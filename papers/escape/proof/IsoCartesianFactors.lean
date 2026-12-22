import IsoCartesianMass

/-! Convert the mapped Newton coefficients without taking differences of masses as units. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


open IsoJets

lemma scalar_ne (φ : Phase →+* E) {w : ℝ} (n : w≠0) : scalar φ w≠0 :=
  (map_ne_zero_iff (scalar φ) (scalar φ).injective).mpr n

lemma gap (φ : Phase →+* E) (m : Data) (t : Edge) :
    φ (straight m t)-φ (baseForce m t)=
    scalar φ (core m t)*(φ (invVar t)^3-φ (invVar (Axial.left t))^3) := by
  simp only [straight,baseForce,core,ends,scalar,RingHom.comp_apply,map_mul,map_neg,map_pow,map_add]
  ring

lemma cross_term (φ : Phase →+* E) (m : Data) (t) :
    φ (mixed m t)=scalar φ (delta m t)*(φ (straight m t)-φ (baseForce m t)) := by
  rw [gap,←mul_assoc,←map_mul,delta,core,show
    (IsoJets.first m t-IsoJets.second m t)/ends m t*(m.G*ends m t)=
    m.G*(IsoJets.first m t-IsoJets.second m t) by field_simp [(ends_pos m t).ne']]
  simp only [mixed,scalar,RingHom.comp_apply,map_sub,map_pow,map_mul]

lemma normalized (φ : Phase →+* E) (m : Data) (t) :
    (IsoSample.base φ t)^3*(φ (straight m t)-φ (baseForce m t))=
    scalar φ (core m t)*(1-(IsoSample.base φ t/side φ t)^3) := by
  rw [gap,IsoSample.inverse,IsoSample.inverse]
  unfold IsoSample.base side
  field_simp [Place.radius φ t,Place.radius φ (Axial.left t)]

lemma radial (φ : Phase →+* E) (m : Data) (t) :
    (IsoSample.base φ t)^3*φ (baseForce m t)=
    -scalar φ (core m t)*(1+scalar φ (massRatio m t)*(IsoSample.base φ t/side φ t)^3) := by
  have n:=scalar_ne φ (ends_pos m t).ne'
  rw [core,massRatio,map_mul,map_div₀]
  simp only [baseForce,map_mul,map_neg,map_pow,IsoSample.inverse,map_add φ,←map_add sc]
  change IsoSample.base φ t ^ 3 * (-(scalar φ m.G) *
    (scalar φ (ends m t)*((IsoSample.base φ t)⁻¹)^3+
    scalar φ (apex m t)*((side φ t)⁻¹)^3))=_
  unfold IsoSample.base side
  field_simp [Place.radius φ t,Place.radius φ (Axial.left t)]

end
end Three.IsoCartesian

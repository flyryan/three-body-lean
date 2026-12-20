import RulerBoost

/-! Adding the current position to the velocity cannot be a free direction on an energy level. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {E : Type} [Field E] {φ : Phase →+* E} {D Z : E → E}


open MvPolynomial
lemma replaced (a : m.Valid r) :
    (observe (relative r)).comp replaceQ=sample r.1.pair r.1.pair := by
  apply MvPolynomial.ringHom_ext
  · intro t
    rw [RingHom.comp_apply,coeffQ]
    change sample r.1.pair r.2.pair (C t)=_
    rw [sample,sample,eval₂Hom_C,eval₂Hom_C]
  intro i
  rw [RingHom.comp_apply,replaceQ,eval₂Hom_X',sample,eval₂Hom_X']
  exact congrFun (read_q a) i

lemma energy_curvature (a : m.Valid r) :
    observe (relative r) (boost (boost m.H))≠0 := by
  rw [second,map_mul,map_ofNat,←RingHom.comp_apply,replaced a,
    sample_eq (r.1.admissible.mpr a.1),m.value_T _ a.2.1]
  apply mul_ne_zero two_ne_zero
  intro z
  apply x_ne a
  rw [zero_kinetic z]
  rfl

theorem At.radial (w : At m h ℓ S φ) (a : S.Nonempty) (d : Law Z)
    (u : Fibre.Fixes φ Z) (k : ¬∀ i, Z (φ (velocity i))=0)
    (c : E) : (Z ∘ φ) ∘ velocity≠c • (φ ∘ position) := by
  intro b
  have l := w.variation d u
  have n : c≠0 := by
    intro e
    rw [e,zero_smul] at b
    exact k (congrFun b)
  have j := determined (l.rule.minus ((law.post φ).scale c))
    (fun r => by
      change Z (φ (sc r))-c*φ (boost (sc r))=0
      rw [show Z (φ (sc r))=0 from l.base r,show boost (sc r)=0 from coeff _,
        map_zero,mul_zero,sub_zero])
    (fun i => by
      change Z (φ (position i))-c*φ (boost (position i))=0
      rw [show Z (φ (position i))=0 from l.fixed i,show boost (position i)=0 from coeff _,
        map_zero,mul_zero,sub_zero])
    (fun i => by
      change Z (φ (velocity i))-c*φ (boost (velocity i))=0
      rw [show boost (velocity i)=position i from congrFun boost_vel i]
      exact sub_eq_zero.mpr (congrFun b i))
  have y (f : Phase) (g : Z (φ f)=0) : φ (boost f)=0 := by
    have v := j f
    change Z (φ f)-c*φ (boost f)=0 at v
    rw [g,zero_sub,neg_eq_zero] at v
    exact (mul_eq_zero.mp v).resolve_left n
  have q := y _ (show Z (φ m.H)=0 from l.energy)
  obtain ⟨r,i⟩ := a
  exact energy_curvature (w.valid r i) ((w.vanishes _).mp
    (y (boost m.H) (by rw [q,d.zero])) _ (Set.mem_image_of_mem relative i))

end
end Three.Ruler

import IsoDegreesFree

/-! Independent derivations exclude every real polynomial relation in two readings. -/
namespace Three.IsoDegrees
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


open ZPlane Polynomial LineChart

def stack : UV ℝ →+* ℝ[X][X] := UV.atPair (C.comp C) X (C X)

lemma stack_inj : Function.Injective stack := by
  let b := eval₂RingHom (UV.c (R:=ℝ)) UV.V
  let d := eval₂RingHom b UV.U
  have e : d.comp stack=RingHom.id _ := by
    apply UV.ext
    · intro a
      simp only [stack,RingHom.comp_apply,UV.at_c,d,b,coe_eval₂RingHom,eval₂_C,RingHom.id_apply]
    · simp only [stack,RingHom.comp_apply,UV.at_u,d,coe_eval₂RingHom,eval₂_X,RingHom.id_apply]
    · simp only [stack,RingHom.comp_apply,UV.at_v,d,b,coe_eval₂RingHom,eval₂_C,eval₂_X,RingHom.id_apply]
  exact Function.Injective.of_comp (f:=d)
    (show Function.Injective (d.comp stack) by rw [e];exact Function.injective_id)

theorem independent {j : ℝ →+* E} {x y : E} (d : LineChart.Free j x y) :
    Function.Injective (UV.atPair j x y) := by
  obtain ⟨i,a,r⟩:=d.exists_pair
  let f:=mapRingHom (put ℝ)
  let g:=a.comp ((put (FieldOf ℝ)).comp f)
  have m : Function.Injective (put ℝ) := IsFractionRing.injective _ _
  have n : Function.Injective (put (FieldOf ℝ)) := IsFractionRing.injective _ _
  have u : Function.Injective f := Polynomial.map_injective _ m
  have v : Function.Injective g := a.injective.comp (n.comp u)
  have b : g.comp stack=UV.atPair j x y := by
    apply UV.ext
    · intro k
      rw [RingHom.comp_apply,stack,UV.at_c,UV.at_c,RingHom.comp_apply]
      change a (put (FieldOf ℝ) ((C (C k)).map (put ℝ)))=j k
      rw [Polynomial.map_C]
      exact (r.upper _).trans (r.lower k)
    · rw [RingHom.comp_apply,stack,UV.at_u,UV.at_u]
      change a (put (FieldOf ℝ) (X.map (put ℝ)))=x
      rw [Polynomial.map_X]
      exact r.main
    rw [RingHom.comp_apply,stack,UV.at_v,UV.at_v]
    change a (put (FieldOf ℝ) ((C X).map (put ℝ)))=y
    rw [Polynomial.map_C]
    exact (r.upper _).trans r.origin
  rw [←b]
  exact v.comp stack_inj

end
end Three.IsoDegrees

import TurnLiftEvaluate

/-! No algebraic velocity ratio over the embedded independent position chart. -/
namespace Three.TurnLift
noncomputable section
open TurnMotion IsoCoefficient LineChart IsoDerivative IsoConic IsoRatio ZPlane LinePole LogPole LineField Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {k j h r s σ B I : K}
  {x y u v d α β γ P Q T z : L} {F : L → L}


theorem exclude (p : Placed ι T (down (ι I) x y) i ρ)
    (fix : ∀ c,F (ι c)=0)
    (m : Orbit F x y u v d α β γ P Q) (l : area x y u v≠0)
    (a : IsoConic.Cover (ι I) (ι k) (ι j) x y d T)
    (w : Spin P Q (ι σ) (ι B))
    (g : IsoParameters.Shape k j) (sq : I^2= -1) (sg : σ= -1 ∨ σ=1)
    (n : B≠0) (nr : r≠0) (ns : s≠0)
    (hr : ι r=α) (hs : ι s=eta (ι I) (ι k) (ι j) α (β/α))
    (ha : ι h=TurnMotion.energy x y u v d α β P Q/2) :
    ¬AlgebraicOver ρ (vel (ι I) u v/bar (ι I) u v) := by
  obtain ⟨d₀,o⟩:=get_scale K
  obtain ⟨D,Z,t⟩:=LineChart.chart o.law
  obtain ⟨e,f⟩:=verified o t g sq sg n nr ns h
  have q:=input o g h nr ns
  have hn : α≠0:=hr ▸ (map_ne_zero_iff _ ι.injective).mpr nr
  have img:=image p a w hn hr hs ha
  have vn:=(map_ne_zero_iff _ ρ.injective).mpr e
  rw [img] at vn
  have k₀:=right_ne_zero_of_mul vn
  have rd:=IsoCoefficient.read p k j
  apply TurnSigned.transcendence t o q (imaginary sq) (o.fixed _) (mark sg)
    (square_ne n) (charge o B) (div_ne_zero (left_ne_zero_of_mul vn) k₀)
    (F:=IsoTransport.scaled F (down (ι I) x y) (bar (ι I) u v)
      (ρ (D (IsoParameters.coordinate (put (FieldOf K)) (scalar K k) (scalar K j)))))
  apply TurnMotion.transport m l a (fix _) rd img e
  · rw [f,map_sub,map_sub,IsoCoefficient.constant p,ha,img,term p a w,kinetic a.sq,TurnMotion.energy]
    ring
  obtain ⟨vx,vz⟩:=rates m (fix I)
  exact coeff p o m.law fix k₀ vz t (IsoParameters.speed_ne t.inj t q.toShape)
    (axis t q) (by rw [rd,←a.upper,vx])

end
end Three.TurnLift

import IsoCoefficientValues

/-! No algebraic velocity ratio above the embedded rational chart. -/
namespace Three.IsoCoefficient
noncomputable section
open ZPlane LogPole LinePole LineField LineChart IsoDerivative Polynomial
variable {K L : Type*} [Field K] [Field L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {k j h r s : K} {T z : L}
  {I x y u v R α γ : L} {F : L → L} {c : ℝ →+* L} {e : ℝ}


open IsoConic

theorem pair [CharZero L] (b : Placed ι T (down I x y) i ρ)
    (a : IsoConic.Cover I (ι k) (ι j) x y (x*R) T)
    (ha : ι h=IsoPositions.energy α (c e) x R u v/2)
    (ra : ι r=α) (sa : ι s=eta I (ι k) (ι j) α (c e)) :
    ρ (IsoParameters.energy (put (FieldOf K)) (scalar K k) (scalar K j)
      (scalar K h) (weightOf r) (weightOf s)) = vel I u v*bar I u v := by
  rw [energy b,ha,ra,sa,a.energy]
  unfold IsoPositions.energy IsoPositions.potential
  rw [vel,bar,div_mul_div_comm,product a.sq]
  ring

theorem exclude [CharZero K] [CharZero L] (b : Placed ι T (down I x y) i ρ)
    (fix : ∀ c, F (ι c)=0)
    (m : IsoRatio.Motion c e F x y u v R α γ) (w : IsoRatio.area x y u v≠0)
    (a : IsoConic.Cover I (ι k) (ι j) x y (x*R) T) (g : IsoParameters.Shape k j)
    (f : F I=0) (ha : ι h=IsoPositions.energy α (c e) x R u v/2)
    (ra : ι r=α) (sa : ι s=eta I (ι k) (ι j) α (c e))
    (nr : r≠0) (ns : s≠0) :
    ¬ AlgebraicOver ρ (vel I u v/bar I u v) := by
  obtain ⟨d,o⟩ := get_scale K
  obtain ⟨D,Z,t⟩ := chart o.law
  have q:=input o g h nr ns
  obtain ⟨p₀,q₀⟩:=speeds a.sq (IsoNull.velocity m w)
  have l:=read b k j
  have img:=pair b a ha ra sa
  apply IsoParameters.transcendence t q (div_ne_zero p₀ q₀)
    (F:=IsoTransport.scaled F (down I x y) (bar I u v)
      (ρ (D (IsoParameters.coordinate (put (FieldOf K)) (scalar K k) (scalar K j)))))
  apply IsoTransport.motion m w a f l img
  · rw [weight t q,map_sub,constant b,ha,img]
  obtain ⟨vx,vz⟩:=IsoTransport.rates m f
  exact coeff b o m.law fix q₀ vz t (IsoParameters.speed_ne t.inj t q.toShape)
    (axis t q) (by rw [l,←a.upper,vx])

end
end Three.IsoCoefficient

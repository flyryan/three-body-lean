import IsoCoefficientLift

/-! Evaluation of the rational functions at actual positions. -/
namespace Three.IsoCoefficient
noncomputable section
open ZPlane LogPole LinePole LineField LineChart IsoDerivative Polynomial
variable {K L : Type*} [Field K] [Field L] {δ : FieldOf K → FieldOf K}
  {ι : K →+* L} {i : FieldOf K →+* L} {ρ : FieldOf (FieldOf K) →+* L}
  {k j h r s : K} {T z : L}


variable (b : Placed ι T z i ρ)
include b

theorem read (k j : K) :
    ρ (IsoParameters.coordinate (put (FieldOf K)) (scalar K k) (scalar K j)) =
      IsoConic.A (ι k) (ι j) T := by
  let a := IsoParameters.shift (scalar K k) (scalar K j)
  let u := IsoParameters.scale (scalar K k) (scalar K j)
  change ρ (scalar (FieldOf K) a + scalar (FieldOf K) u *
      (coordinate (FieldOf K)+(coordinate (FieldOf K))⁻¹)) = _
  rw [map_add,map_mul,map_add,map_inv₀,b.main,b.upper,b.upper]
  simp only [a,u,IsoConic.A,IsoCover.read,IsoParameters.shift,IsoParameters.scale,
    map_div₀,map_pow,map_one,map_add,b.lower]

theorem constant (h : K) :
    ρ (put (FieldOf K) (C (scalar K h))) = ι h := by
  change ρ (scalar (FieldOf K) (scalar K h)) = _
  rw [b.upper,b.lower]

theorem charged (r : K) :
    ρ (put (FieldOf K) (C (weightOf r))) = ι r/z := by
  change ρ (scalar (FieldOf K) (weightOf r)) = _
  rw [b.upper,weightOf,map_div₀,b.lower,b.origin]

theorem energy (k j h r s : K) :
    ρ (IsoParameters.energy (put (FieldOf K)) (scalar K k) (scalar K j)
      (scalar K h) (weightOf r) (weightOf s)) =
      ι h + ((ι r/z)/(IsoConic.A (ι k) (ι j) T + 1)+(ι s/z)/(T-T⁻¹)) := by
  have p : ρ (put (FieldOf K) X)=T:=b.main
  rw [IsoParameters.energy,map_add,map_add,map_div₀,map_div₀,map_add,map_one,
    map_sub,map_inv₀,p,read b,constant b,charged b,charged b]

end
end Three.IsoCoefficient

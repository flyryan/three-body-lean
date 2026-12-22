import IsoDerivativeDetermine

/-! The coefficient derivation scales the common distance and fixes the base field. -/
namespace Three.IsoDerivative
noncomputable section
open ZPlane LinePole LineField Polynomial LineChart IsoTransport
variable {K L : Type*} [Field K] [Field L] [CharZero L] {j : K →+* L} {i : FieldOf K →+* L}
  {ρ : FieldOf (FieldOf K) →+* L} {T z q p a : L} {F : L → L} {δ : FieldOf K → FieldOf K}
  {D Z : FieldOf (FieldOf K) → FieldOf (FieldOf K)} {A : FieldOf (FieldOf K)}


structure Scale (K : Type*) [Field K] (δ : FieldOf K → FieldOf K) : Prop where
  law : Law δ
  radial : δ (coordinate K) = coordinate K
  fixed : ∀ c, δ (scalar K c)=0

theorem get_scale (K : Type*) [Field K] [CharZero K] : ∃ δ, Scale K δ := by
  obtain ⟨d,_,o,f⟩:=atOrigin K
  exact ⟨_,o.law.scale (coordinate K),by rw [o.dz,mul_one],
    fun c => by rw [f,mul_zero]⟩

theorem lower (b : Placed j T z i ρ) (d : Scale K δ) (l : Law F)
    (fix : ∀ c, F (j c)=0) (m : q≠0) (hz : F z=2*q)
    (a : L) (u : FieldOf K) :
    IsoTransport.scaled F z q a (i u) = a*i (δ u) := by
  have v : Rule i (IsoTransport.scaled F z q a ∘ i) := (l.scale (z*a/(2*q))).pre i
  have w : Rule i (fun x => a*i (δ x)) := (d.law.post i).scale a
  apply LineChart.unique v w _ _ u
  · simp only [Function.comp_apply,d.radial,b.origin,IsoTransport.scaled,hz]
    field_simp
  intro c
  simp only [Function.comp_apply,b.lower,IsoTransport.scaled,fix,d.fixed,map_zero,mul_zero]

end
end Three.IsoDerivative

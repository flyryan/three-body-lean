import LineTableFinal

/-! At zero in a finite extension, realize the chart with the specified constants and variable. -/
namespace Three.LinePlaces
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {s z : E} {D : E → E} {i : K →+* E} {j h : FieldOf K →+* E}


omit [CharZero K] in
theorem origin [IsAlgClosed K] (m : Param i s j) (u : FiniteDimensional j.fieldRange E)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0) :
    ∃ P : LineValue.Point K E, P.i=i ∧ LineTame.Data P (logD D s) s := by
  let R : Subfield E := j.fieldRange
  let g : K[X] →+* R := j.rangeRestrictField.comp (LineChart.put K)
  let _ : Algebra K[X] R := g.toAlgebra
  let _ : Algebra K[X] E := (R.subtype.comp g).toAlgebra
  let _ : IsScalarTower K[X] R E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : FiniteDimensional R E := u
  let _ : FaithfulSMul K[X] R := (faithfulSMul_iff_algebraMap_injective ..).mpr
    (j.rangeRestrictField.injective.comp (LineChart.parameter K).inj)
  let _ : IsFractionRing K[X] R := by
    apply IsFractionRing.of_field
    rintro ⟨y,x,rfl⟩
    obtain ⟨p,q,n,b⟩ := (LineChart.parameter K).cover x
    refine ⟨p,q,Subtype.ext ?_⟩
    change j x=j (LineChart.put K p)/j (LineChart.put K q)
    rw [←map_div₀,(eq_div_iff n).mpr b]
  have v : algebraMap K[X] E X = s := m.var
  have b : (algebraMap K[X] E).comp C=i := RingHom.ext m.base
  obtain ⟨P,e,y⟩ := LineRing.exists_data K E R (logD_law l s)
    (fun c => by
      change s*D (j (scalar K c))=0
      rw [m.base,f,mul_zero]) (by rw [v,logD,d,mul_one])
  rw [v] at y
  exact ⟨P,e.trans b,y⟩

end
end Three.LinePlaces

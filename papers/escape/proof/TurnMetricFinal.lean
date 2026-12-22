import TurnMetricSplit

/-! The metric cannot vanish even over an unordered differential field. -/
namespace Three.TurnMetric
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {β : E} {q : ℚ}


theorem closed [IsAlgClosed E] {e γ T S h : E} (a : e≠0) (y : γ≠0) (g : γ-1≠0)
    (fe : D e=0) (fg : D γ=0) (ft : D T=0) (fs : D S=0) (fh : D h=0)
    (s : TurnShape.System D R w β e γ T S h) : metric γ R (sizeRate D R w)≠0 := by
  let U:=LineFlex.constants s.law
  have : IsAlgClosed U:=LineGaps.closed s.law
  have gap : (⟨γ,fg⟩:U)-1≠0:=fun q=>g (congrArg U.subtype q)
  have ny : (⟨γ,fg⟩:U)≠0:=fun q=>y (congrArg U.subtype q)
  have ne : (⟨e,fe⟩:U)≠0:=fun q=>a (congrArg U.subtype q)
  exact nonsingular (D:=D) (i:=U.subtype) (w:=w) (R:=R) (β:=β)
    (T:=⟨T,ft⟩) (S:=⟨S,fs⟩) (h:=⟨h,fh⟩) (fun c=>c.property) gap ny ne s

theorem nonzero {e γ T S h : E} (a : e≠0) (y : γ≠0) (g : γ-1≠0)
    (fe : D e=0) (fg : D γ=0) (ft : D T=0) (fs : D S=0) (fh : D h=0)
    (s : TurnShape.System D R w β e γ T S h) : metric γ R (sizeRate D R w)≠0 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨U,r,k⟩:=extend_rule i.injective (s.law.post i)
  have d (x : E) : i (D x)=U (i x):=(k x).symm
  have f (x : E) (h : D x=0) : U (i x)=0:=by rw [←d,h,map_zero]
  have t : i γ-1≠0:=by rw [←map_one i,←map_sub];exact (map_ne_zero i).mpr g
  have p:=closed ((map_ne_zero i).mpr a) ((map_ne_zero i).mpr y) t
    (f _ fe) (f _ fg) (f _ ft) (f _ fs) (f _ fh) ((TurnGalois.mapped i s.law r d).mpr s)
  apply (map_ne_zero i).mp
  simpa only [metric,sizeRate,N,map_mul,map_add,map_sub,map_pow,map_div₀,
      map_one,map_ofNat,d] using p

end
end Three.TurnMetric

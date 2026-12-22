import TurnSizeVary

/-! Return to the original field and its time constants. -/
namespace Three.TurnSize
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape TurnOrder LineBranch LinePolynomial LineAdjoin
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P P₀ P₁ : LineValue.Point K E} {H D : E → E} {R w z x y : E} {F : Finset E}
  {i : K →+* E} {j : LineChart.FieldOf K →+* E}
  {e γ T S h r a b c d u v l m : K}
  {k : ℝ →+* K} {α : ℝ} {β : E}


theorem free {c : ℝ →+* E} {γ T S h : E} (l : 0<α)
    (g : c α*(γ-1)=8) (t : TurnAway.Axis T S) (f : ∀ a,D (c a)=0)
    (fg : D γ=0) (ft : D T=0) (fs : D S=0) (fh : D h=0)
    (s : TurnShape.System D R w β (c α) γ T S h)
    (n : metric γ R (sizeRate D R w)≠0) :
    ∃ W, Law W ∧ (∀ a,D a=0 → W a=0) ∧ W R=0 ∧ W w=1 := by
  let i:=algebraMap E (AlgebraicClosure E)
  obtain ⟨U,r,y⟩:=extend_rule i.injective (s.law.post i)
  have d (x : E) : i (D x)=U (i x):=(y x).symm
  have a (x : E) (h : D x=0) : U (i x)=0:=by rw [←d,h,map_zero]
  have b : i (c α)*(i γ-1)=8:=by rw [←map_one i,←map_sub,←map_mul,g,map_ofNat]
  have m : metric (i γ) (i R) (sizeRate U (i R) (i w))≠0:=by
    simpa only [metric,sizeRate,N,map_mul,map_add,map_sub,map_pow,map_div₀,
      map_one,map_ofNat,d] using (map_ne_zero i).mpr n
  obtain ⟨W,u,w₀,x,v⟩:=closed_field (c:=i.comp c) l b ((axis_map i).mpr t)
    (fun t=>a _ (f t)) (a _ fg) (a _ ft) (a _ fs) (a _ fh)
    ((TurnGalois.mapped i s.law r d).mpr s) m
  obtain ⟨V,j,a₁,q⟩:=LineZero.restrict i u (v.symm ▸ one_ne_zero : W (i w)≠0)
  exact ⟨V,j,fun x h₀=>a₁ _ (w₀ _ (a _ h₀)),a₁ _ x,q⟩

end
end Three.TurnSize

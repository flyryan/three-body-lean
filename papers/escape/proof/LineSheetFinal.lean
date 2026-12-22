import LineSheetGap

/-! A second independent variation changes scale and fixes the shape. -/
namespace Three.LineSheet
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineBalance LineAverage
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {a b c : ℝ} {k : ℝ →+* K} {s x A B : E} {D : E → E} {i : K →+* E}


theorem radial [IsAlgClosed K] [IsAlgClosed E]
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s)) :
    ∃ U, Law U ∧ (∀ c, U (i c)=0) ∧ U s=0 ∧ U x=x := by
  obtain ⟨j,m⟩ := LinePlaces.variable_map l d f
  obtain ⟨W,v,g,h⟩ := LineKinetic.vary (transcendental ha hb hc m l d f r)
  have y (c) : W (i c)=0 := g ⟨_,⟨_,m.base c⟩⟩
  have z : W s=0 := g ⟨_,⟨_,m.var⟩⟩
  exact ⟨_,v.scale x,fun c => by rw [y,mul_zero],by rw [z,mul_zero],by rw [h,mul_one]⟩

theorem independent [IsAlgClosed K] [IsAlgClosed E]
    (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (l : Law D) (d : D s=1) (f : ∀ c, D (i c)=0)
    (r : LineValue.System D x A B (LineBalance.first (i (k a)) (i (k b)) (i (k c)) s)
      (turn (i (k a)) (i (k b)) (i (k c)) s)) :
    LineChart.Free i x s := by
  obtain ⟨U,g,h,z,v⟩ := radial ha hb hc l d f r
  exact ⟨U,D,g,l,h,f,by rw [v];exact r.gap,z,by rw [d]; exact one_ne_zero⟩

end
end Three.LineSheet

import LineOrderedProjection

/-! Normalize both force components with the square of the first gap. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}
  {M h : ℝ} {x y u v : E} {D : E → E}


theorem normalize (A B C X Y : E) (n : X≠0) (o : Y≠0) (l : X+Y≠0) :
    X^2 * (-((A+B)/X^2) - -C/Y^2 - C/(X+Y)^2) =
      LineBalance.first A B C (Y/X) ∧
    X^2 * (-(-A/X^2) - (B+C)/Y^2 - A/(X+Y)^2) =
      LineBalance.second A B C (Y/X) := by
  unfold LineBalance.first LineBalance.Δ LineBalance.second
  rw [show 1+Y/X=(X+Y)/X by field_simp]
  constructor <;> field_simp; ring

theorem motion (d : LineReal.System ι x y u v D h a w p q r)
    (t : Metric a w p q r M) :
    LineGaps.Motion ι D (gap ι x y a) (gap ι x y w) (gap ι u v a) (gap ι u v w)
      (p*r/M) (p*q/M) (q*r/M) := by
  obtain ⟨A,B,C,R,S,T⟩ := weights t
  obtain ⟨n,o,l⟩ := d.nz
  rw [gap_sum] at l
  have z := normalize (ι (p*r/M)) (ι (p*q/M)) (ι (q*r/M)) _ _ n o l
  refine ⟨d.law,d.fixed,n,?_,?_,?_,?_⟩
  · rw [gap_deriv d.law d.fixed,d.xdot,d.ydot]
  · rw [gap_deriv d.law d.fixed,d.xdot,d.ydot]
  · rw [projection d,A,B,C,map_add,map_neg];exact z.1
  rw [projection d,R,S,T,map_add,map_neg];exact z.2

end
end Three.LineOrdered

import ExitOffRead

/-! Conditional independence for the actual coefficients and the free-line quadratics. -/
namespace Three.ExitOff
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


set_option maxHeartbeats 620000 in
theorem separate (p : Scalene v) (m : Data) (d : δ≠0) (n : g≠0)
    (o : isolated l (center v (offset m v δ))) (a : l≠i) (b : l≠j) (c : i≠j)
    {G C : ℝ→Point}
    (h : tracks (table m v (offset m v δ) g) (radius v (offset m v δ))
      (center v (offset m v δ)) G C) :
    ExitAlong.free (triple (ExitColumn.height v (offset m v δ)) (pick m v l) (pick m v i) G C) :=
  ExitView.free (p:=table m v (offset m v δ) g)
    (L:=ExitColumn.height v (offset m v δ)) (M:=pick m v l) (N:=pick m v i) p m d o a b c
    (by rw [table_a];exact visible p m d n l)
    (selects p m (offset m v δ) g l) (sum_reading p m d n l)
    (selects p m (offset m v δ) g i) (other p m d n c) h

theorem independent (p : Scalene v) (m : Data) (d : δ≠0) (n : g≠0)
    {G C : ℝ→Point}
    (h : tracks (table m v (offset m v δ) g) (radius v (offset m v δ))
      (center v (offset m v δ)) G C) :
    ∃ M N : Observe,ExitAlong.free (triple (ExitColumn.height v (offset m v δ)) M N G C) := by
  obtain ⟨l,hl⟩:=ExitLine.distinct p m d
  have o : isolated l (center v (offset m v δ)) := fun i a=>hl i (Ne.symm a)
  have w : ∃ i j : Edge,l≠i ∧ l≠j ∧ i≠j := by
    cases l
    · exact ⟨.y,.z,by decide⟩
    · exact ⟨.z,.x,by decide⟩
    · exact ⟨.x,.y,by decide⟩
  obtain ⟨i,j,a,b,c⟩:=w
  exact ⟨_,_,separate p m d n o a b c h⟩

end
end Three.ExitOff

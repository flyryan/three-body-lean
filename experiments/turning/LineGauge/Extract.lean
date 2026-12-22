module

public import LineGauge.Rows

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

open Four Tilt Horizon Set Rows

/-- For equally spaced outer pairs, normalize their two gaps to one.
The middle gap remains arbitrary. The exceptional projective direction
is retained as the second chart. -/
theorem extract {m : List4} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
    {U B : Four.Row Label ℝ} {r : ℝ} (hr : 0<r)
    (n : ¬LineCensus.PairedOrder m)
    (o : InOrder U (2+2*r) (4+2*r)) (t : LineZero.Turn m I Q V₀ U B) :
    ∃ (μ : List4) (b : Bool) (e : ℝ), (∀ i,0<μ i) ∧ ¬LineCensus.PairedOrder μ ∧
      (b=true → e=0) ∧ Spans μ (x r) (chart b e) := by
  let G : LineChart.Frame := ⟨2+2*r,4+2*r,by linarith,by linarith⟩
  have w : G.v=G.u+2 := by simp [G];ring
  obtain ⟨M,a,q,k,h,s⟩:=source (G:=G) (by rw [w];linarith) n o t
  have c:=Scale.shrink s (by norm_num : (0:ℝ)<1/2)
  rw [centers G r rfl w] at c
  have v : (if a then q else (1:ℝ))≠0 ∨ (if a then (1:ℝ) else q)≠0 := by
    cases a <;> simp
  obtain ⟨b,e,j,u⟩:=Rows.move c v
  have f : 0<((1:ℝ)/2)^3 := by norm_num
  exact ⟨_,b,e,fun i=>mul_pos f (k i),preserve f.ne' h,j,u⟩

end
end LineGauge

import ExitColumnPick

/-! The first observation cancels both free directions but sees every force column. -/
namespace Three.ExitColumn
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


theorem omit_free (v q : Point) : height v q v=0 ∧ height v q q=0 := by
  change vol (speed v) (ExitPlane.slope v q) (cov v v)=0 ∧
    vol (speed v) (ExitPlane.slope v q) (cov v q)=0
  constructor <;> simp only [vol,weigh,blade,ExitPlane.slope,cov,speed,norm2] <;> ring

theorem columns (h : Scalene v) (m : Data) (d : δ≠0) (n : g≠0) (i : Edge) :
    height v (offset m v δ) (drive m v g i) ≠0 ∧
    ∀ x : V ℝ,edgeAt v i ⋆₃ x=0 →
    (∀ j,j≠i → pick m v j (act m v g i x)=0) ∧
    ((edgeAt v i ×₃ x) ⋆₃ pole v≠0 → pick m v i (act m v g i x)≠0) := by
  exact ⟨visible h m d n i,fun _ e=>⟨fun _ a=>side h m g a e,survives h m n e⟩⟩

end
end Three.ExitColumn

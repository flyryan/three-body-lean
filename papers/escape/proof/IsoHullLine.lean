import IsoHullBearing

/-! The altitude line is read from the initial position or its derivative. -/
namespace Three.IsoHull
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineLaunch IsoSample IsoDegrees Stretch
variable {m : Data} {h : ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {w : Bool → V ℝ}


lemma nontrivial (k : r∈m.shell h 0) (a : Match m t (hull m r)) (l : ¬AlongLine r) :
    Axial.H t r.1.pair ≠ 0 ∨ Axial.H t r.2.pair ≠ 0 := by
  by_contra! u
  have y : area r=0 := by
    by_contra d
    exact Axial.both d t true u.1
  obtain ⟨j,d⟩:=tilt_real (base_ne k.1 t) (a.axes (level k) (seed k.1) false)
  have e : r.2.pair=j • r.1.pair := by
    apply Stretch.unique (t:=t)
    · exact d.trans (Axial.scale j t false _).symm
    exact (u.2.trans (by rw [u.1,smul_zero] : (0:V ℝ)=j • Axial.H t r.1.pair)).trans
      (Axial.scale j t true _).symm
  apply l
  refine ⟨y,?_,?_⟩
  · rw [e,show x (j • r.1.pair)=j • x r.1.pair from rfl,cross_scaled,cross_self,smul_zero]
  rw [e,show Ruler.y (j • r.1.pair)=j • Ruler.y r.1.pair from rfl,cross_scaled,
    show x r.1.pair ×₃ Ruler.y r.1.pair=0 from y,smul_zero]

def ref (t : Edge) (r : Snapshot) (W T : V ℝ) : Prop :=
  W=Place.bearing t r.1.pair ∧ ((∃ a : ℝ, T=a • Axial.H t r.1.pair) ∨
    (∃ a : ℝ, T=a • Axial.H t r.2.pair))

lemma convert_line {T U D : V ℝ} (i : U≠0) (a : ∃ z : ℝ,U=z • D)
    (b : ∃ z : ℝ,T=z • D) : ∃ z : ℝ,T=z • U := by
  obtain ⟨j,e⟩:=a
  obtain ⟨l,f⟩:=b
  have z : j≠0:=by
    rintro rfl
    exact i (e.trans (zero_smul _ _))
  refine ⟨l/j,?_⟩
  rw [e,smul_smul,div_mul_cancel₀ _ z,f]

end
end Three.IsoHull

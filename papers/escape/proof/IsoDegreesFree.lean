import IsoSampleFinal

/-! A free velocity forces independent base and side lengths. -/
namespace Three.IsoDegrees
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {S : Set Snapshot}
  {t : Edge} {F W : E → E} {r : Snapshot}


theorem freedom [LinearOrder E] [IsStrictOrderedRing E]
    (w : Ruler.At m h 0 S φ) (u : m.Persists S) (a : Match m t S)
    (n : ∃ r∈S,area r≠0) (b : ¬algebraicRates S) :
    LineChart.Free (φ.comp sc) (side φ t) (IsoSample.base φ t) := by
  obtain ⟨D,F,d,f,e,l,y,z⟩:=((Stretch.axes n w.level a).moves w u b).split
  change D ∘ pos φ t false=pos φ t false at e
  change F ∘ pos φ t false=0 at y
  change F ∘ pos φ t true=pos φ t true at z
  have nn := IsoSample.norm w n t false
  have hh := IsoSample.norm w n t true
  have x : D (IsoSample.base φ t)≠0 := by
    intro m₁
    have o:=congrArg D (size φ t)
    rw [dif_dot d.law,e,powerD d.law,m₁,mul_zero] at o
    exact nn (by linear_combination o/2)
  have p : F (IsoSample.base φ t)=0 := by
    have o:=congrArg F (size φ t)
    rw [dif_dot f.law,y,zero_dot,dot_zero,add_zero,powerD f.law] at o
    norm_num at o
    exact o.resolve_left (Place.radius φ t)
  refine ⟨F,D,f.law,d.law,f.fixed,d.fixed,?_,p,x⟩
  intro q
  have o:=congrArg F (IsoSample.span w a)
  have g : F (4:E)=0 := by rw [← map_ofNat (φ.comp sc) 4]; exact f.fixed 4
  rw [dif_dot f.law,z,IsoPair.width,f.law.sub,prodD f.law,g,
    powerD f.law,powerD f.law,p,q] at o
  exact hh (by linear_combination o/2)

end
end Three.IsoDegrees

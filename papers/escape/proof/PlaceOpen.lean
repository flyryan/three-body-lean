import PlacePosition

/-! A small change in positions leaves room on the same energy level at every moving state. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}

open Filter Topology


def Room (m : Data) (h : ℝ) (x : Point) := Apart x ∧ 0≤h+m.potential (m.body x)

lemma open_length (x y : Point) (i : Edge) :
    ContinuousAt (fun a : ℝ => RealPhase.dist (x+a • y) i) 0 := by
  have f : ContinuousAt (fun a : ℝ => sides (x+a • y) i) 0 := by
    have b (a : ℝ) : sides (x+a • y) i=sides x i+a • sides y i :=
      (Axial.add i false _ _).trans (congrArg (_+·) (Axial.scale a i false _))
    simp only [b]
    exact continuousAt_const.add (Frame.cScale (continuousAt_id' _) continuousAt_const)
  simp only [RealPhase.dist,←Axial.edge]
  exact (Frame.cDot f f).sqrt

lemma energy_q (m : Data) (x : Point) :
    m.potential (m.body x)=m.G*m.m₁*m.m₂/dist x .x+
      m.G*m.m₂*m.m₃/dist x .y+m.G*m.m₁*m.m₃/dist x .z := by
  have j (t : Triple) : m.potential t=m.G*m.m₁*m.m₂/dist t.pair .x+
      m.G*m.m₂*m.m₃/dist t.pair .y+m.G*m.m₁*m.m₃/dist t.pair .z := by
    rw [t.dist_x,t.dist_y,t.dist_z];rfl
  rw [j,body_pair]

lemma open_room (k : Apart x) (w : 0<h+m.potential (m.body x)) (y : Point) :
    ∀ᶠ a : ℝ in 𝓝 0, Room m h (x+a • y) := by
  have n (i : Edge) : dist (x+(0:ℝ) • y) i≠0 := by rw [zero_smul,add_zero];exact k i
  have v (i : Edge) := (open_length x y i).eventually_ne (n i)
  have d : ContinuousAt (fun a : ℝ => h+m.potential (m.body (x+a • y))) 0 := by
    simp only [energy_q]
    exact continuousAt_const.add (((continuousAt_const.div (open_length x y .x) (n _)).add
      (continuousAt_const.div (open_length x y .y) (n _))).add
      (continuousAt_const.div (open_length x y .z) (n _)))
  have b := continuousAt_const.eventually_lt d (show 0<h+m.potential (m.body (x+(0:ℝ) • y)) by
    rw [zero_smul,add_zero];exact w)
  filter_upwards [v .x,v .y,v .z,b] with a l r e u
  exact ⟨fun i => by cases i;exact l;exact r;exact e,le_of_lt u⟩

end
end Three.Place

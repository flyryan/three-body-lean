import PlaceRadial

/-! Exact test for the real projection on positions, including the boundary at rest. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}


structure Directions (m : Data) (h : ℝ) (t : Edge) (S : Set Snapshot) (J : V ℝ → V ℝ → Prop) : Prop where
  cone : ∀ W T, J W T → ∀ a : ℝ, J W (a • T)
  test : ∀ r : Snapshot, r∈S ↔ Test m h t J r

structure Position (m : Data) (h : ℝ) (t : Edge) (J : V ℝ → V ℝ → Prop) (q : Triple) : Prop where
  apart : q.apart
  center : m.Centered q
  energy : 0≤h+m.potential q
  arms : dist q.pair (Axial.left t)=dist q.pair (Axial.right t)
  altitude : J (bearing t q.pair) (Axial.H t q.pair)

theorem Directions.project (d : Directions m h t S J) (q : Triple) :
    (∃ v : Triple, (q,v)∈S) ↔ Position m h t J q := by
  constructor
  · rintro ⟨v,k⟩
    have y := (d.test _).mp k
    exact ⟨y.valid.1,y.valid.2.1,room y.energy,y.arms,y.altitude⟩
  intro g
  obtain ⟨v,c,e,b,j⟩ := radial g.apart g.energy
  refine ⟨v,(d.test _).mpr ⟨⟨g.apart,g.center,c⟩,e,g.arms,?_,?_,?_,g.altitude,?_⟩⟩
  · change Axial.axis t false q.pair ×₃ Axial.axis t false v.pair=0
    rw [j,Axial.scale,cross_scaled,cross_self,smul_zero]
  · change Axial.axis t true q.pair ×₃ Axial.axis t true v.pair=0
    rw [j,Axial.scale,cross_scaled,cross_self,smul_zero]
  · change B t q.pair ⋆₃ Axial.axis t true v.pair=0
    rw [j,Axial.scale,dot_mul,show B t q.pair ⋆₃ Axial.axis t true q.pair=0 from bisector g.arms,
      mul_zero]
  change J _ (Axial.axis t true v.pair)
  rw [j,Axial.scale]
  exact d.cone _ _ g.altitude b

end
end Three.Place

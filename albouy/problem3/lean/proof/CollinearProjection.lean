import CollinearLanding

/-! A position is represented exactly when it has the allowed orientation, order and enough potential energy. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


structure Position (m : Data) (h : ℝ) (σ : Edge → ℝ) (J : V ℝ → Prop) (q : Triple) : Prop where
  apart : q.apart
  center : m.Centered q
  energy : 0≤h+m.potential q
  order : Order σ q.pair
  line : J (bearing .x q.pair)

lemma Row.scale {E : Type} [Field E] {u : V E} {x : Idx → E} (i : Row u x) (b : E) :
    Row u (b • x) := by
  obtain ⟨⟨l,f⟩,⟨z,c⟩⟩ := i
  constructor
  · exact ⟨b*l,(Axial.scale b .x false x).trans (by
      change b • B .x x=_
      rw [f,smul_smul])⟩
  exact ⟨b*z,(Axial.scale b .y false x).trans (by
    change b • B .y x=_
    rw [c,smul_smul])⟩

theorem Lines.project (d : Lines m h S σ J) (q : Triple) :
    (∃ v : Triple, (q,v)∈S) ↔ Position m h σ J q := by
  constructor
  · rintro ⟨v,k⟩
    have y := (d (q,v)).mp k
    exact ⟨y.valid.1,y.valid.2.1,Place.room y.energy,y.order,y.line⟩
  intro g
  obtain ⟨v,c,e,b,j⟩ := radial g.apart g.energy
  have z : m.Valid (q,v) := ⟨g.apart,g.center,c⟩
  refine ⟨v,(d (q,v)).mpr ⟨z,e,g.order,g.line,?_⟩⟩
  change Row (bearing .x q.pair) v.pair
  rw [j]
  have f : Row (bearing .x q.pair) q.pair := Order.row (r:=(q,v)) g.order z
  exact Row.scale f b

end
end Three.Collinear

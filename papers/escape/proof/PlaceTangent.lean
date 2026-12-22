import PlaceSymmetry

/-! The direction criterion implies tangency, and it allows all kinetic choices on every represented line. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ} {J : V ℝ → V ℝ → Prop}

open Filter Topology


lemma Directions.tangent (s : S ⊆ m.shell h 0) (l : Match m t S)
    (d : Directions m h t S J) : Axial.tangent S := by
  apply Place.contact s
  intro r i
  filter_upwards [nearBearing (s i).1 ((d.test r).mp i).base] with a g k
  apply (d.project _).mpr
  refine ⟨(Triple.admissible _).mp (by rw [m.body_pair];exact k.1),m.body_centered _,
    k.2,?_,?_⟩
  · rw [m.body_pair]
    exact armShift s l i a
  rw [m.body_pair,g]
  exact displace d i a

lemma Directions.whole (d : Directions m h t S J) (i : (q,v)∈S)
    {p : Triple} (l : m.Centered p) (x : m.kinetic p=m.kinetic v)
    (y : Along t (fun j => Axial.axis t j q.pair) p.pair) : (q,p)∈S := by
  have a := (d.test _).mp i
  obtain ⟨c,b⟩ := y false
  obtain ⟨z,f⟩ := y true
  change B t p.pair=c • B t q.pair at b
  change Axial.H t p.pair=z • Axial.H t q.pair at f
  refine (d.test _).mpr ⟨⟨a.valid.1,a.valid.2.1,l⟩,?_,a.arms,?_,?_,?_,a.altitude,?_⟩
  · change m.energy q p=h
    rw [Data.energy,x]
    exact a.energy
  · exact show B t q.pair ×₃ B t p.pair=0 by rw [b,cross_scaled,cross_self,smul_zero]
  · exact show Axial.H t q.pair ×₃ Axial.H t p.pair=0 by rw [f,cross_scaled,cross_self,smul_zero]
  · change B t q.pair ⋆₃ Axial.H t p.pair=0
    rw [f,dot_mul]
    exact mul_eq_zero.mpr (Or.inr (bisector a.arms))
  change J _ (Axial.H t p.pair)
  rw [f]
  exact d.cone _ _ a.altitude z

lemma Directions.full (d : Directions m h t S J) (i : r∈S) (n : r.2.pair≠0)
    (k : ∀ j, Axial.axis t j r.1.pair≠0) : Full S r.1 :=
  continuum ((d.test _).mp i).valid.2.2 n k (fun _ l x y => d.whole i l x y)

end
end Three.Place

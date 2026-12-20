import CollinearEllipse

/-! A short straight displacement preserves edge directions and hence every position equation to first order. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {σ : Edge → ℝ} {J : V ℝ → Prop} {U : V ℝ}


open Filter Topology

lemma Lines.edge (d : Lines m h S σ J) (i : r∈S) (j : Edge) :
    ∀ᶠ a : ℝ in 𝓝 0, bearing j (r.1.pair+a • r.2.pair)=bearing j r.1.pair := by
  have v := ((d _).mp i).valid
  obtain ⟨l,b,c⟩ := d.fixed _ i
  exact nearBearing v (Ruler.axes (Ruler.x_ne v) l b c j false)

lemma Lines.tangent (s : S ⊆ m.shell h 0) (d : Lines m h S σ J) :
    Axial.tangent S := by
  apply Place.contact s
  intro r i
  filter_upwards [d.edge i .x,d.edge i .y,d.edge i .z] with a b c e k
  have f (j : Edge) : bearing j (r.1.pair+a • r.2.pair)=bearing j r.1.pair := by
    cases j <;> assumption
  have p := (d r).mp i
  apply (d.project _).mpr
  refine ⟨(Triple.admissible _).mp (by rw [m.body_pair];exact k.1),m.body_centered _,k.2,?_,?_⟩
  · intro j
    rw [m.body_pair,f j,b,p.order j]
  rw [m.body_pair,b]
  exact p.line

lemma Lines.free (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (d : Lines m h S σ J) : ¬algebraicRates S := by
  obtain ⟨r,i⟩ := has_snapshot ((same_prime s).mp p)
  obtain ⟨t,n⟩ := Ruler.selected (s i).1
  have a : Axes t S := by
    refine ⟨⟨r,i,n⟩,fun r j => ?_⟩
    obtain ⟨l,b,c⟩ := d.fixed r j
    exact Ruler.axes (Ruler.x_ne (s j).1) l b c t
  obtain ⟨v,j,h⟩ := d.smaller i
  exact basicOpen s p a ⟨_,j,h⟩ (fun _ k g _ => d.full k g)

end
end Three.Collinear

module

public import LineAtlas.Obstruction
public import LineNormal.Orient

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open Four Tilt Horizon Beam Strait Filter Topology Set
variable {m : Label→ℝ} {I : Set ℝ} {Q V₀ : ℝ→Four.Row Label ℝ}
  {U B : Four.Row Label ℝ} {F : LineChart.Frame} {β : ℝ}

lemma orient (o : InOrder U F.u F.v) (a : Apart U) :
    ∃ x, Line x U ∧ x ⬝ᵥ x=1 ∧ StrictMono (Beam.angle U x) := by
  obtain ⟨x,y,z,l,v⟩:=(o.straight a).choose
  have q:=o.frame a l v.en
  have k : StrictMono (sites F.u F.v):=LineOpen.increasing F.first F.last
  rcases lt_or_gt_of_ne q.ne with b|b
  · have d : Line (-x) U := by
      intro i j
      rw [l i j]
      simp only [Beam.angle,dotProduct_neg,smul_neg,←neg_smul,neg_sub_neg,neg_sub]
    refine ⟨-x,d,by simp [v.en],?_⟩
    intro i j ij
    have r:=mul_lt_mul_of_neg_left (k ij) b
    rw [←q.coord,←q.coord] at r
    simp only [Beam.angle,dotProduct_neg,neg_lt_neg_iff]
    simp only [axis,sub_dotProduct] at r
    exact (sub_lt_sub_iff_right _).mp r
  refine ⟨x,l,v.en,?_⟩
  intro i j ij
  have r:=mul_lt_mul_of_pos_left (k ij) b
  rw [←q.coord,←q.coord] at r
  simp only [axis,sub_dotProduct] at r
  exact (sub_lt_sub_iff_right _).mp r

theorem different (h : Chart F) : F.v-F.u≠2 := by
  obtain ⟨A,k,g⟩:=h
  intro e
  exact (by decide +kernel : (6:K31)-3≠2) ((g.y.sub g.x).eq (.nat 2) e)

lemma asymmetry (h : Chart F) (o : InOrder U F.u F.v) (a : Apart U)
    {x : Tilt.V ℝ} (l : Line x U) (u : x ⬝ᵥ x=1) :
    ¬LineCensus.Mirror (Beam.angle U x) := by
  intro z
  have q:=o.frame a l u
  have w:=z 0 1
  change Beam.angle U x 3-Beam.angle U x 2=Beam.angle U x 1-Beam.angle U x 0 at w
  have t : axis U 0 x 3-axis U 0 x 2=axis U 0 x 1 := by
    simpa only [axis,sub_dotProduct,sub_sub_sub_cancel_right,Beam.angle] using w
  rw [q.coord 1,q.coord 2,q.coord 3,←mul_sub] at t
  exact different h (mul_left_cancel₀ q.ne t)

/-- The unequal outer gaps rule out a reflection, even for equal masses. -/
lemma force_class (h : Chart F) (o : InOrder U F.u F.v) (s : Separate m I Q V₀ U)
    (f : ∀ᶠ r in atTop,leanOn (Q r)) (w : ¬Plane I Q) :
    ¬LineCensus.PairedOrder m ∧ ¬Beam.Independent m U := by
  obtain ⟨x,l,u,r⟩:=orient o s.away
  have t : Separate (fun i=>1*m i) I Q V₀ U:=by simpa using s
  have q:=asymmetry h o s.away l u
  obtain ⟨a,b⟩:=(LineCensus.alternative zero_lt_one s.run.mass t f w l u r).resolve_left
    (fun g=>q g.2)
  exact ⟨a,by simpa using (LineCensus.steady_iff l u _).mp b⟩

end

end LineAtlas

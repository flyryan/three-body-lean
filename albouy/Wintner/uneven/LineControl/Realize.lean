module

public import LineControl.Witness

@[expose] public section
noncomputable section
namespace LineControl
open LinePack
open LineGuard Four Tilt Beam Horizon Set Filter Topology
open scoped Matrix Classical
variable {m : Label→ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ} {I : Set ℝ}
  {X : Vec ℝ} {G : ℝ}

lemma crooked {r : Row Label ℝ} (o : openTriangles r) : ¬Straight r := by
  rintro ⟨z,_,w⟩
  obtain ⟨a,f⟩:=w 0 2
  obtain ⟨b,g⟩:=w 1 2
  apply o 0 1 2 (by decide) (by decide) (by decide)
  change (r 0-r 2) 0 * (r 1-r 2) 2 - (r 1-r 2) 0 * (r 0-r 2) 2 = 0
  rw [f,g]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem realizable (g : 0<G) (p : ∀ i,0<m i) (d : Function.Injective X) :
    ∃ T q v, Separate (fun i=>G*m i) (Ioi T) q v (Chords.speed X) ∧
      Plane (Ioi T) q ∧ (∀ t∈Ioi T,openTriangles (q t) ∧ ¬Straight (q t)) := by
  obtain ⟨T,r,w,s,⟨n,hn,h⟩,b⟩:=witness g p d
  obtain ⟨U,k⟩:=eventually_atTop.mp b
  have hi : Ioi (max T U) ⊆ Ioi T := Ioi_subset_Ioi (le_max_left _ _)
  refine ⟨max T U,r,w,
    ⟨⟨s.run.mass,isOpen_Ioi,isPreconnected_Ioi,fun t a=>s.run.apart t (hi a),
      fun t a=>s.run.first t (hi a),fun t a=>s.run.second t (hi a)⟩,
      eventually_gt_atTop _,s.away,s.limit⟩,
    ⟨n,hn,fun t a=>h t (hi a)⟩,?_⟩
  intro t a
  have e:=k t ((le_max_right _ _).trans (mem_Ioi.mp a).le)
  exact ⟨e,crooked e⟩

/-- The particular diagram is central, and actual examples exist with
no three positions in a line on the chosen future interval. -/
theorem central_case (g : 0<G) :
    Centrality 3 6 8 195 52 21 780 ∧
    ∃ T q v u, Separate (fun i=>G*specimen i) (Ioi T) q v u ∧
      InOrder u 3 6 ∧ Plane (Ioi T) q ∧
      (∀ t∈Ioi T,openTriangles (q t) ∧ ¬Straight (q t)) := by
  have d : Function.Injective (sites (3:ℝ) 6) := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [sites]
  obtain ⟨T,r,w,s,n,b⟩:=realizable g specimen_pos d
  refine ⟨sample.1,T,r,w,_,s,?_,n,b⟩
  intro i
  funext k
  fin_cases k <;> simp [Chords.speed,sites]

end LineControl

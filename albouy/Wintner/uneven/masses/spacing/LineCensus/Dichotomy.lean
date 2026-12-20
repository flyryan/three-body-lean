module

public import LineCensus.Entries
public import LineCensus.Count

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

variable {G κ : ℝ} {π : Order} {m X : Four.Label→ℝ} {u : Row Four.Label ℝ}

/-- Contraposition of the reflection test for an ordered central diagram. -/
lemma classified_order (p : ∀ i,0<m i) (d : Apart u)
    (e : ∀ i j,len (u i-u j)=|X i-X j|)
    (z : StrictMono (X ∘ π)) (h : Steady m X κ) (a : PairedOrder (m ∘ π)) :
    Moves m u := by
  have f:= reversal (m:=m ∘ π) (fun i=>p (π i)) z (h.permutation π) a
  have r : Moves (m ∘ π) (u ∘ π) := by
    refine ⟨EqualStep.flip,⟨0,d _ _ (π.injective.ne (by decide))⟩,
      EqualStep.pair_iff.mpr a,fun i j=>?_⟩
    simp only [Function.comp_apply,e]
    rw [show X (π (EqualStep.flip i))-X (π (EqualStep.flip j))=X (π j)-X (π i) from f i j,
      abs_sub_comm]
  have v:=move_permute π.symm r
  simpa [Function.comp_def] using v

lemma fits (p : ∀ i,0<m i) (d : Apart u) (w : ¬Moves m u)
    (e : ∀ i j,len (u i-u j)=|X i-X j|)
    (f : π∈orders) (z : StrictMono (X ∘ π)) (h : Steady m X κ) :
    distances u∈remaining m := by
  have b: ¬PairedOrder (m ∘ π):=fun a=>w (classified_order p d e z h a)
  refine Finset.mem_image.mpr ⟨π,Finset.mem_filter.mpr ⟨f,b⟩,?_⟩
  have r : Entry m π X:=⟨z,κ,h⟩
  rw [←r.unique p]
  funext i j
  simp only [lengths,distances,e]

/-- Any non-reflection example fits one of at most twelve normalized tables.
The tables do not depend on the force unit, the speed unit or a boost. -/
theorem table {I : Set ℝ} {q v : ℝ→Row Four.Label ℝ}
    (g : 0<G) (p : ∀ i,0<m i) (r : Separate (fun i=>G*m i) I q v u)
    (late : ∀ᶠ t in atTop,Flat (q t)) (w : ¬Plane I q)
    (h : Beam.Straight u) (n : ¬Moves m u) :
    ¬Beam.Independent (fun i=>G*m i) u ∧ distances u∈remaining m := by
  have k : ¬Beam.Independent (fun i=>G*m i) u :=
    fun a=>n (required g p r late w a).moves
  refine ⟨k,?_⟩
  obtain ⟨x,y,z,l,ort⟩:=h.choose
  obtain ⟨κ,b⟩:=(steady_iff l ort.en _).mpr k
  obtain ⟨σ,f,s⟩:=forward_sort (l.inject r.away)
  have a:=remove_gravity g b
  rcases s with t|t
  · exact fits p r.away n (span l ort.en) f t a
  exact fits p r.away n (X:=fun i=> -Beam.angle u x i)
    (fun i j=>by rw [span l ort.en,neg_sub_neg,abs_sub_comm]) f t a.reflect

theorem outside (g : 0<G) (p : ∀ i,0<m i) (d : Apart u) (h : Beam.Straight u)
    (e : distances u ∉ remaining m) : Realizable G m u ↔ Moves m u := by
  refine ⟨?_,sufficient g p (.inl d) (of_straight h)⟩
  rintro ⟨T,q,v,k⟩
  by_contra n
  exact e (table g p ⟨k.physical,eventually_gt_atTop T,d,k.linear⟩
    ((eventually_gt_atTop T).mono k.planar) k.changes h n).2

end LineCensus

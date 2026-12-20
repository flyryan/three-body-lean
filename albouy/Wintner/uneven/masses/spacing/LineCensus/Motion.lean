module

public import LineCensus.Witness

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

variable {m : Label→ℝ} {G : ℝ}

lemma Paired.sort (s : Paired m) :
    ∃ π : Equiv.Perm Label,m (π 0)=m (π 3) ∧ m (π 1)=m (π 2) := by
  rcases s with h|h|h
  · exact ⟨Equiv.swap 3 1,h.1,h.2.symm⟩
  · exact ⟨Equiv.swap 3 2,h.1,h.2⟩
  exact ⟨Equiv.refl _,h⟩

/-- Noncentral collinear limiting velocities and an actual absence of a
fixed plane, even though the configuration is eventually planar. -/
def Turns (G : ℝ) (m : Label→ℝ) : Prop :=
  ∃ I q v u, Separate (fun i=>G*m i) I q v u ∧ Beam.Straight u ∧
    Beam.Independent (fun i=>G*m i) u ∧ (∀ᶠ t in atTop,Flat (q t)) ∧ ¬Plane I q

/-- The same labeled limits can occur with a turning plane or a fixed plane.
In the second example every triple is noncollinear. -/
theorem Paired.both (s : Paired m) (g : 0<G) (p : ∀ i,0<m i) :
    ∃ π : Equiv.Perm Label, let u := Chords.speed (sites ∘ π)
    Apart u ∧ Beam.Independent (fun i=>G*m i) u ∧ Realizable G m u ∧
    ∃ T q v, Separate (fun i=>G*m i) (Ioi T) q v u ∧ Plane (Ioi T) q ∧
      (∀ t∈Ioi T,LineControl.openTriangles (q t) ∧ ¬Beam.Straight (q t)) := by
  obtain ⟨π,a,b⟩:=s.sort
  have r : Function.Injective sites :=
    fun _ _ h=>by_contra fun w=>sep _ _ w (by simp [Chords.speed,h])
  have k:=r.comp π.symm.injective
  have d : Apart (Chords.speed (sites ∘ π.symm)) :=
    fun i j h v=>h (k (congrFun v 2))
  have l:=permute π.symm (off_center (m:=fun i=>G*m (π i))
    (fun i=>mul_pos g (p _)) (congrArg (G*·) a) (congrArg (G*·) b))
  rw [show (fun i=>G*m (π i)) ∘ π.symm=(fun i=>G*m i) by funext i; simp] at l
  have e:=move_permute π.symm (mirrored (m:=m ∘ π) ⟨a,b⟩)
  rw [show (m ∘ π) ∘ π.symm=m by funext i; simp] at e
  exact ⟨π.symm,d,l,sufficient g p (.inl d) (axis_flat _) e,
    LineControl.realizable g p k⟩

theorem characterized (g : 0<G) (p : ∀ i,0<m i) : Turns G m ↔ Paired m := by
  constructor
  · rintro ⟨I,q,v,u,s,l,n,f,w⟩
    exact two_pairs s.away l (required g p s f w n)
  intro h
  obtain ⟨π,a,n,⟨T,q,v,r⟩,-⟩:=h.both g p
  refine ⟨Ioi T,q,v,_,⟨r.physical,eventually_gt_atTop T,a,r.linear⟩,
    axis_line _,n,?_,r.changes⟩
  filter_upwards [eventually_gt_atTop T] with t k
  exact r.planar t k

end LineCensus

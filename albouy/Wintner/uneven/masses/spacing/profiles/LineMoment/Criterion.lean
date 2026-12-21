module

public import LineMoment.Shear
public import LineCensus.Motion
public import Firth.Realize
public import Compass.Limits

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}

open LineCensus

/-- In the regular case the matching is a single symmetry on the entire
interval. This assertion includes the noncentral diagrams. -/
theorem actual (g : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (f : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (l : Gives (fun i=>G*m i) q u b) (a : Slope u b β)
    (n : ¬exceptional β) :
    Paired m ∧ ∃ σ : Equiv.Perm Label, σ≠1 ∧ Function.Involutive σ ∧
      (∀ i,m (σ i)=m i) ∧
      ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) := by
  have w:= (Chords.local_iff s.run g (by decide) np).mp (LineMoment.affine s f np l a n)
  obtain ⟨σ,ne,i,p,h⟩:=w.symmetry hm
  obtain ⟨o,x,y,z,α,γ,ax⟩:=a
  have d : Straight u := ⟨x,fun r=>by
    have e:=ax.orthogonal.en; rw [r,zero_dotProduct] at e; exact zero_ne_one e,
    fun i j=>⟨_,ax.line i j⟩⟩
  have changed : ∃ j,σ j≠j := by
    by_contra! k
    exact ne (Equiv.ext k)
  have pass:=Compass.diagram s.away s f changed i p
    (fun t ht j k=>(h t ht).2.1.lengths j k)
  exact ⟨two_pairs s.away d pass,σ,ne,i,p,fun t ht=>⟨(h t ht).1,(h t ht).2.1⟩⟩

lemma supports (p : Paired m) : Chords.Pairs m := by
  rcases p with h|h|h
  · exact ⟨0,2,1,3,by decide,h.1,h.2,by decide⟩
  · exact ⟨0,1,2,3,by decide,h.1,h.2,by decide⟩
  · exact ⟨0,1,3,2,by decide,h.1,h.2,by decide⟩

theorem prescribe (g : 0<G) (hm : ∀ i,0<m i) (p : Paired m) (β : ℝ) :
    Reach (fun i=>G*m i) β :=
  (all_shears (by decide) g hm).mpr (.inl (supports p)) β

/-- The absolute shear is prescribed. This is both necessary and sufficient
except possibly at zero, one half and the square root of three over two. -/
theorem realizable (g : 0<G) (hm : ∀ i,0<m i) (n : ¬exceptional β) :
    Reach (fun i=>G*m i) β ↔ Paired m := by
  refine ⟨?_,fun p=>prescribe g hm p β⟩
  rintro ⟨T,q,v,u,b,μ,s,f,np,_,_,l,a⟩
  exact (actual g hm s ((eventually_gt_atTop T).mono f) np l a n).1

end LineMoment

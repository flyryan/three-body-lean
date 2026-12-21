module

public import LineBridge.Actual

@[expose] public section
noncomputable section
namespace LineBridge
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}

open LineCensus

open EqualStep LineMoment

theorem actual (g : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (f : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (l : Gives (fun i=>G*m i) q u b) (a : Slope u b β)
    (j : β≠0) (k : 4*β^2≠1) :
    Paired m ∧ ∃ σ : Equiv.Perm Label, σ≠1 ∧ Function.Involutive σ ∧
      (∀ i,m (σ i)=m i) ∧
      ∀ t∈I, Chords.Central σ m (q t) ∧ Chords.Central σ m (v t) := by
  have w:= (Chords.local_iff s.run g (by decide) np).mp (affine s l f np a j k)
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

theorem by_order (g : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (f : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (l : Gives (fun i=>G*m i) q u b) (a : Slope u b β)
    (j : β≠0) (k : 4*β^2≠1) (r : StrictMono (fun i=> u i ⬝ᵥ x)) :
    PairedOrder m ∧ Echoes u ∧ Echoes b ∧
    ∀ t∈I,Chords.Central EqualStep.flip m (q t) ∧ Chords.Central EqualStep.flip m (v t) := by
  obtain ⟨_,σ,d,_,w,c⟩:=LineBridge.actual g hm s f np l a j k
  have track:=tracks s (π:=σ) (b₀:=m) (fun t ht=>(c t ht).1)
  have nev : ∃ j,σ j≠j := by
    by_contra! k
    exact d (Equiv.ext k)
  have st (i j : Label) : |u (σ i) ⬝ᵥ x - u (σ j) ⬝ᵥ x|=|u i ⬝ᵥ x - u j ⬝ᵥ x| := by
    have h:=congrArg (fun y=>y ⬝ᵥ x) ((track i).trans (track j).symm)
    simp only [add_dotProduct] at h
    rw [abs_sub_comm (u i ⬝ᵥ x)]
    congr 1
    linarith
  have id : σ=EqualStep.flip := (identify r nev st).1
  subst σ
  have eu:=from_center (Chords.central_of_common hm w ⟨_,track⟩)
  exact ⟨pair_iff.mp w,eu,offset (fun i=>congrArg (G*·) (w i)) eu l
    (s.late.mono fun t ht=>from_center (c t ht).1),c⟩

theorem realizable (g : 0<G) (hm : ∀ i,0<m i) (j : β≠0) (k : 4*β^2≠1) :
    Reach (fun i=>G*m i) β ↔ Paired m := by
  refine ⟨?_,fun p=>prescribe g hm p β⟩
  rintro ⟨T,q,v,u,b,μ,s,f,np,_,_,l,a⟩
  exact (LineBridge.actual g hm s ((eventually_gt_atTop T).mono f) np l a j k).1

theorem exact_order (g : 0<G) (hm : ∀ i,0<m i) (d : Straight u)
    (r : StrictMono (fun i=> u i ⬝ᵥ x)) (j : β≠0) (k : 4*β^2≠1) :
    Possible (fun i=>G*m i) u β ↔ (m 0=m 3 ∧ m 1=m 2) ∧ u 1+u 2=u 3+u 0 := by
  constructor
  · rintro ⟨T,q,v,b,s,l,f,np,a⟩
    obtain ⟨p,eu,_,_⟩:=LineBridge.by_order g hm s ((eventually_gt_atTop T).mono f) np l a j k r
    exact ⟨p,eu.sum 2⟩
  rintro ⟨p,h⟩
  refine every g hm d (fun i j a k=>a (r.injective (congrArg (· ⬝ᵥ x) k))) p ?_ β
  rw [Echoes,eq_sub_of_add_eq h.symm]
  abel

theorem fixed_data (g : 0<G) (hm : ∀ i,0<m i) (r : StrictMono (fun i=> u i ⬝ᵥ x))
    (a : Slope u b β) (j : β≠0) (k : 4*β^2≠1) :
    (∃ T q v,Separate (fun i=>G*m i) (Ioi T) q v u ∧ Gives (fun i=>G*m i) q u b ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q) ↔
    PairedOrder m ∧ Echoes u ∧ Echoes b ∧ Wide u b := by
  constructor
  · rintro ⟨T,q,v,s,h,f,np⟩
    obtain ⟨p,eu,eb,_⟩:=LineBridge.by_order g hm s ((eventually_gt_atTop T).mono f) np h a j k r
    exact ⟨p,eu,eb,fun k d t=>by by_contra hk;exact np (s.plane h 0 k hk d t)⟩
  rintro ⟨p,eu,eb,d⟩
  exact LineMoment.build g hm p (fun i j a k=>a (r.injective (congrArg (· ⬝ᵥ x) k))) eu eb d


#print axioms actual
#print axioms realizable
#print axioms fixed_data

end LineBridge

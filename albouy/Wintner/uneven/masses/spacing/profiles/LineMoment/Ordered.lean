module

public import LineMoment.Criterion
public import LineCensus.Ordered

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}
open EqualStep LineCensus

lemma antipodal (w : ∀ i,m (EqualStep.flip i)=m i) (h : Echoes u) :
    Echoes (force m u) := by
  have t := linked_image h.link 0
  have d (i : Label) : force m u i= -(force m u (EqualStep.flip i)) := by
    simpa only [move,Tilt.mirror,Bool.false_eq_true,↓reduceIte,dotProduct_zero,
      mul_zero,zero_div,zero_smul,sub_zero] using
      ((congrArg (fun a=>force m a i) t).trans
        (image_force w 0 _ false u i))
  have e:=d 0
  have f:=d 1
  change force m u 0= -force m u 3 at e
  change force m u 1= -force m u 2 at f
  unfold Echoes
  rw [e,f]
  abel

lemma offset (w : ∀ i,m (EqualStep.flip i)=m i) (h : Echoes u)
    (l : Gives m q u b) (a : ∀ᶠ t in atTop,Echoes (q t)) : Echoes b := by
  have f := tendsto_pi_nhds.mp l.tend
  refine tendsto_nhds_unique_of_eventuallyEq ((f 3).sub (f 0))
    (((f 1).sub (f 0)).add ((f 2).sub (f 0))) ?_
  filter_upwards [a] with t ht
  have v:=antipodal w h
  unfold Echoes at h ht v
  simp only [corrected,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    add_sub_add_comm,sub_sub_sub_comm,←smul_sub,ht,h,v,smul_add]
  abel

theorem ordered (g : 0<G) (hm : ∀ i,0<m i)
    (s : Separate (fun i=>G*m i) I q v u) (f : ∀ᶠ t in atTop,leanOn (q t))
    (np : ¬Plane I q) (l : Gives (fun i=>G*m i) q u b) (a : Slope u b β)
    (n : ¬exceptional β) (r : StrictMono (fun i=> u i ⬝ᵥ x)) :
    PairedOrder m ∧ Echoes u ∧ Echoes b ∧
    ∀ t∈I,Chords.Central EqualStep.flip m (q t) ∧ Chords.Central EqualStep.flip m (v t) := by
  obtain ⟨_,σ,d,_,w,c⟩:=actual g hm s f np l a n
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

end LineMoment

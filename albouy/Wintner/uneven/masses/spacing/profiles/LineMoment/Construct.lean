module

public import LineMoment.Ordered
public import Compass.Chords

@[expose] public section
noncomputable section
namespace LineMoment
open Four Tilt Horizon Beam Strait Firth Set Filter Topology
open scoped Matrix Classical
variable {m : Label → ℝ} {q v : ℝ → Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {o : Label} {x y z : V ℝ} {α β γ G μ : ℝ}
open EqualStep LineCensus

/-- The two limiting relative diagrams admit no common fixed plane. -/
def Wide (u b : Row Label ℝ) : Prop :=
  ∀ n : V ℝ, (∀ i j,(u i-u j) ⬝ᵥ n=0) → (∀ i j,(b i-b j) ⬝ᵥ n=0) → n=0

lemma flat_of_sum (s : Echoes u) (e : Apart u) : leanOn u := by
  obtain ⟨n,hn,f,g⟩:=normal_two (sub_ne_zero.mpr (e 3 0 (by decide))) (u 1-u 2)
  refine Compass.flat_from (i:=3) (j:=0) (k:=1) (l:=2) (u:=u)
    ⟨by decide,by decide,by decide,by decide,by decide,by decide⟩ hn f g ?_
  have t:=s.sum 2
  change u 1+u 2=u 3+u 0 at t
  rw [Compass.bridge,t,sub_self,zero_dotProduct]

lemma build (g : 0<G) (hm : ∀ i,0<m i) (p : PairedOrder m)
    (e : Apart u) (hu : Echoes u) (hb : Echoes b) (r : Wide u b) :
    ∃ T q v,Separate (fun i=>G*m i) (Ioi T) q v u ∧ Gives (fun i=>G*m i) q u b ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q := by
  obtain ⟨T,q,v,s,h⟩:=Outbound.prescribe (fun i=>mul_pos g (hm i)) e b
  have w:=s.symmetric h 0 (fun i=>congrArg (G*·) (pair_iff.mpr p i)) hu.link hb.link
  refine ⟨T,q,v,s,h,fun t ht=>flat_of_sum (echoes_of_link (w t ht).1) (s.run.apart t ht),?_⟩
  intro l
  obtain ⟨n,hn,x,y⟩:=Beam.common s h l
  exact hn (r n x y)

/-- Exact test with every velocity and every corrected offset specified.
    The order is the order of the velocity projections. -/
theorem fixed_data (g : 0<G) (hm : ∀ i,0<m i) (r : StrictMono (fun i=> u i ⬝ᵥ x))
    (a : Slope u b β) (n : ¬exceptional β) :
    (∃ T q v,Separate (fun i=>G*m i) (Ioi T) q v u ∧ Gives (fun i=>G*m i) q u b ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q) ↔
    PairedOrder m ∧ Echoes u ∧ Echoes b ∧ Wide u b := by
  constructor
  · rintro ⟨T,q,v,s,h,f,np⟩
    obtain ⟨p,eu,eb,_⟩:=ordered g hm s ((eventually_gt_atTop T).mono f) np h a n r
    exact ⟨p,eu,eb,fun k d t=>by by_contra hk;exact np (s.plane h 0 k hk d t)⟩
  rintro ⟨p,eu,eb,d⟩
  exact build g hm p (fun i j a k=>a (r.injective (congrArg (· ⬝ᵥ x) k))) eu eb d

end LineMoment

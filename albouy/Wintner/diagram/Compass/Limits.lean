module

public import Compass.Tail
public import Horizon.Turn

@[expose] public section
noncomputable section
namespace Compass
open Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {i j k l : Label} {m : Label → ℝ} {u b : Row Label ℝ}
  {x y z d n : V ℝ} {q v : ℝ → Row Label ℝ} {I : Set ℝ}
  {σ : Equiv.Perm Label} {r t G : ℝ}
/-- On a forward unbounded interval the squared relative speeds in the
limiting diagram inherit even a symmetry known only at arbitrarily late times. -/
lemma speeds (h : Tendsto v atTop (𝓝 u))
    (s : ∃ᶠ t in atTop, ∀ i j,len (v t (σ i)-v t (σ j))=len (v t i-v t j)) :
    ∀ i j, edge u (σ i) (σ j)=edge u i j := by
  have c (i j : Label) : Continuous (fun r => edge r i j) := by
    unfold edge
    fun_prop
  intro i j
  have F := isClosed_eq (c (σ i) (σ j)) (c i j)
  exact F.mem_of_frequently_of_tendsto (s.mono (fun t ht => by
    change edge (v t) (σ i) (σ j)=edge (v t) i j
    rw [edge,edge,←len_sq,←len_sq,ht])) h

lemma diagram (d : Four.Apart u) (s : Separate (fun i=>G*m i) I q v u)
    (f : ∀ᶠ t in atTop, Flat (q t)) (z : ∃ i,σ i≠i) (c : Function.Involutive σ)
    (a : ∀ i,m (σ i)=m i)
    (h : ∀ t∈I,∀ i j,len (v t (σ i)-v t (σ j))=len (v t i-v t j)) :
    Pass m u := by
  obtain ⟨i,p⟩:=z
  exact ⟨s.flat f,σ,⟨i,d _ _ p⟩,c,a,speeds s.speeds (s.late.mono h).frequently⟩

/-- Even without excluding central velocity configurations, passing is
equivalent to having a realization with a fixed mass-preserving symmetry. -/
theorem symmetric_iff (g : 0<G) (p : ∀ i,0<m i) (d : Four.Apart u) :
    (∃ T q v, VelocityTriangle.Future (fun i=>G*m i) T q v u ∧
      ∃ σ : Equiv.Perm Label, (∃ i,σ i≠i) ∧ Function.Involutive σ ∧
        (∀ i,m (σ i)=m i) ∧ ∃ w e, ∀ t∈Ioi T,Linked σ w e (q t) ∧ Linked σ w e (v t))
        ↔ Pass m u := by
  refine ⟨?_,fun h=>h.produce g p d⟩
  rintro ⟨T,q,v,H,σ,z,c,a,w,e,h⟩
  have s : Separate (fun i=>G*m i) (Ioi T) q v u :=
    ⟨H.physical,eventually_gt_atTop _,d,H.linear⟩
  refine diagram d s (s.late.mono H.planar) z c a ?_
  intro t ht i j
  rw [(h t ht).2 i j,move_length]

end Compass

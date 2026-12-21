module

public import ExitTest.Realization
public import LineCensus.Grid

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Beam Set Filter Topology Compass LineCensus
open scoped Matrix Classical
variable {G : ℝ} {m : Four.Label→ℝ} {u b : Row Four.Label ℝ}

/-- Fixed limiting velocities, offsets free. The tests are algebraic and
do not involve a motion. Gravity is absorbed in the masses. -/
def possible (L : List (Algebraic Four.Label)) (G : ℝ)
    (m : Four.Label → ℝ) (u : Row Four.Label ℝ) : Prop :=
  ∃ b, Passes L (fun i => G*m i) u b ∧ ¬Common u b

lemma positive_tail (a : Realized (fun i => G*m i) u b) : Realizable G m u := by
  obtain ⟨T,q,v,s,d,f,w⟩:=a
  have z : Ioi (max T 1) ⊆ Ioi T := Ioi_subset_Ioi (le_max_left _ _)
  have r : Separate (fun i => G*m i) (Ioi (max T 1)) q v u :=
    ⟨⟨s.run.mass,isOpen_Ioi,isPreconnected_Ioi,fun t h => s.run.apart t (z h),
      fun t h => s.run.first t (z h),fun t h => s.run.second t (z h)⟩,
      eventually_gt_atTop _,s.away,s.limit⟩
  exact ⟨_,q,v,lt_of_lt_of_le zero_lt_one (le_max_right _ _),r.run,fun t h => f t (z h),
    fun e => w ((fixed_iff 0 s d).mpr ((fixed_iff 0 r d).mp e)),r.limit,r.speeds⟩

variable (r : Route (action Four.Label) (invTime Four.Label) (test Four.Label))
include r

theorem feasible (g : 0<G) (p : ∀ i,0<m i) (a : Four.Apart u) :
    Realizable G m u ↔ possible (checklist _ r) G m u := by
  constructor
  · rintro ⟨T,q,v,f⟩
    have s : Separate (fun i => G*m i) (Ioi T) q v u :=
      ⟨f.physical,eventually_gt_atTop T,a,f.linear⟩
    obtain ⟨b,d⟩:=s.constant
    exact ⟨b,(whole_tail r s d).mp (s.late.mono f.planar),
      mt (fixed_iff 0 s d).mpr f.changes⟩
  rintro ⟨b,d⟩
  exact positive_tail ((realize r 0 (fun i=>mul_pos g (p i)) a).mpr d)

/-- The exact subset of the old candidate tables realized by a turn. -/
def accepted (L : List (Algebraic Four.Label)) (G : ℝ) (m : Four.Label→ℝ) :=
  (remaining m).filter fun A => ∃ u, Four.Apart u ∧ Straight u ∧
    distances u=A ∧ possible L G m u

omit r in
lemma at_most (L : List (Algebraic Four.Label)) (G : ℝ) (m : Four.Label→ℝ) :
    (accepted L G m).card ≤ 12 :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans (LineCensus.bound _)

theorem shapes (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) (A : MetricTable) :
    A ∈ accepted (checklist _ r) G m ↔
      ∃ u, Four.Apart u ∧ Straight u ∧ distances u=A ∧ Realizable G m u := by
  constructor
  · intro e
    obtain ⟨u,a,l,b,f⟩:=(Finset.mem_filter.mp e).2
    exact ⟨u,a,l,b,(feasible r g p a).mpr f⟩
  rintro ⟨u,a,l,rfl,f⟩
  refine Finset.mem_filter.mpr ⟨?_,u,a,l,rfl,(feasible r g p a).mp f⟩
  have w : ¬Moves m u := fun h => n (two_pairs a l ((geometric (.inl a)).mpr
    ⟨of_straight l,h⟩))
  exact by_contra fun e => w ((outside g p a l e).mp f)

end ExitTest

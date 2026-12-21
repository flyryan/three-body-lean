module

public import ExitTest.Candidates
public import ExitTest.Equations

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Beam Set Filter Topology Compass LineCensus
open scoped Matrix Classical
variable {G : ℝ} {m : Four.Label→ℝ} {u b : Row Four.Label ℝ}

/-- The orientation may be chosen. The endpoints in the order determine
a positive direction for reading the scalar projections. -/
def inOrder (π : Order) (u : Row Four.Label ℝ) : Prop :=
  ∃ x, x ⬝ᵥ x=(1:ℝ) ∧ Beam.Line x u ∧ StrictMono (Beam.angle u x ∘ π)

lemma inOrder.straight {π : Order} (e : inOrder π u) : Straight u := by
  obtain ⟨x,a,l,_⟩:=e
  have w : x≠0 := fun z => by rw [z,zero_dotProduct] at a; exact zero_ne_one a
  exact ⟨x,w,fun i j => ⟨_,l i j⟩⟩

lemma sorted (a : Four.Apart u) (h : Straight u) :
    ∃ π ∈ orders, inOrder π u := by
  obtain ⟨x,y,z,l,s⟩:=h.choose
  obtain ⟨π,w,k⟩:=forward_sort (l.inject a)
  refine ⟨π,w,?_⟩
  rcases k with k|k
  · exact ⟨x,s.en,l,k⟩
  · refine ⟨-x,by simp [s.en],?_,?_⟩
    · intro i j
      simp only [Beam.angle,dotProduct_neg,neg_sub_neg,smul_neg]
      rw [←neg_smul,neg_sub]
      exact l i j
    · simpa only [Beam.angle,Function.comp_def,dotProduct_neg] using k

variable {π : Order}

theorem only_table (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m)
    (a : Four.Apart u) (l : inOrder π u) (f : Realizable G m u) :
    distances u=candidate m π := by
  have w := l.straight
  have d : ¬Moves m u := fun e => n (two_pairs a w ((geometric (.inl a)).mpr
    ⟨of_straight w,e⟩))
  obtain ⟨T,q,v,r⟩:=f
  have y:=(table g p ⟨r.physical,eventually_gt_atTop T,a,r.linear⟩
    ((eventually_gt_atTop T).mono r.planar) r.changes w d).1
  obtain ⟨x,e,t,z⟩:=l
  obtain ⟨k,b⟩:=(steady_iff t e _).mpr y
  have H : Entry m π (Beam.angle u x) := ⟨z,k/G,remove_gravity g b⟩
  exact (chart t e).trans (H.unique p)

/-- Successful orders, defined entirely over real numbers, with no equations
of motion among the conditions on the witnesses. -/
def successful (L : List (Algebraic Four.Label)) (G : ℝ) (m : Four.Label→ℝ) :=
  orders.filter fun π => ∃ u b, inOrder π u ∧ Feasible L (fun i => G*m i) u b

def taken (G : ℝ) (m : Four.Label→ℝ) (A : MetricTable) :=
  ∃ u, Four.Apart u ∧ Straight u ∧ distances u=A ∧ Realizable G m u

variable (r : Route (action Four.Label) (invTime Four.Label) (test Four.Label))

def testsAt (r : Route (action Four.Label) (invTime Four.Label) (test Four.Label)) :=
  (checklist _ r).flatMap coefficients

include r

theorem witness (g : 0<G) (p : ∀ i,0<m i) :
    (∃ b, Feasible (testsAt r) (fun i => G*m i) u b) ↔
      Four.Apart u ∧ Realizable G m u := by
  simp only [testsAt,feasible_data]
  constructor
  · rintro ⟨b,d,h⟩
    exact ⟨d,(feasible r g p d).mpr ⟨b,h⟩⟩
  rintro ⟨d,f⟩
  obtain ⟨b,h⟩:=(feasible r g p d).mp f
  exact ⟨b,d,h⟩

theorem order_iff (g : 0<G) (p : ∀ i,0<m i) :
    π∈successful (testsAt r) G m ↔ π ∈ orders ∧
      ∃ u, Four.Apart u ∧ inOrder π u ∧ Realizable G m u := by
  rw [successful,Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,b,l,d⟩
    obtain ⟨a,x⟩:=(witness r g p).mp ⟨b,d⟩
    exact ⟨u,a,l,x⟩
  rintro ⟨u,a,l,x⟩
  obtain ⟨b,d⟩:=(witness r g p).mpr ⟨a,x⟩
  exact ⟨u,b,l,d⟩

theorem subset_iff (g : 0<G) (p : ∀ i,0<m i) (n : ¬Paired m) (A : MetricTable) :
    A ∈ (successful (testsAt r) G m).image (candidate m) ↔ taken G m A := by
  constructor
  · intro e
    obtain ⟨π,y,rfl⟩:=Finset.mem_image.mp e
    obtain ⟨u,a,l,f⟩:=((order_iff r g p).mp y).2
    exact ⟨u,a,l.straight,only_table g p n a l f,f⟩
  rintro ⟨u,a,l,rfl,f⟩
  obtain ⟨π,w,t⟩:=sorted a l
  exact Finset.mem_image.mpr ⟨π,(order_iff r g p).mpr ⟨w,u,a,t,f⟩,
    (only_table g p n a t f).symm⟩

end ExitTest

module

public import Horizon.Map

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

lemma joint_edge (a : y≠0) (b : z≠0) : ∃ i j, jump y i j≠0 ∧ jump z i j≠0 := by
  obtain ⟨i,j,p⟩ : ∃ i j, jump y i j≠0 := by by_contra! e;exact a (no_jump e)
  by_contra! d
  have f (o : Label) : jump z i o=0 := by
    by_cases h : jump y i o=0
    · have w : jump y j o≠0 := by unfold jump at *;intro v;apply p;linear_combination h-v
      unfold jump at *
      linear_combination d i j p + d j o w
    exact d i o h
  apply b
  apply no_jump
  intro k l
  unfold jump at *
  linear_combination f l-f k

lemma Marks.active (h : Marks m u x y z k) :
    ∃ i j, i<j ∧ mixed (chart m u i j) := by
  obtain ⟨i,j,p,d⟩ := joint_edge
    (fun e : y=0 => h.basis (by simp [e,tri])) (fun e : z=0 => h.basis (by simp [e,tri]))
  have v : i≠j := fun e => p (by rw [e,jump,sub_self])
  have w := (h.straddle i j).mpr ⟨p,d⟩
  rcases lt_or_gt_of_ne v with t|t
  · exact ⟨i,j,t,w⟩
  exact ⟨j,i,t,by rwa [reverse_chart]⟩

def portion (m : Label → ℝ) (u : Row Label ℝ) (g : Profile) (y z : V ℝ) (p : Axis.Edge) :=
  interaction m (groupK m u g) z y p

lemma Marks.zero (h : Marks m u x y z k) (i j : Label) (w : mixed (chart m u i j)) :
    ∑ p∈Axis.pairs, portion m u (chart m u i j) y z p=0 := by
  obtain ⟨c,a⟩ := h.groups _ (listed _ _ _ _) w
  have v := overlap_act h.mass (group_fair m u (chart m u i j)) z y
  rw [a,overlap_mul,overlap_symm,h.ortho,mul_zero,eq_neg_iff_add_eq_zero,zero_add] at v
  exact v

lemma Marks.cross_eq (h : Marks m u x y z k) (i j : Label) (w : mixed (chart m u i j)) :
    ∑ p∈Axis.pairs, portion m u (chart m u i j) y x p=0 := by
  let g := chart m u i j
  have e := congrArg (fun c => (spine k g/width k g)*c) (h.zero _ _ w)
  rw [mul_sum,mul_zero] at e
  refine Eq.trans (sum_congr rfl ?_) e
  rintro ⟨a,b⟩ _
  unfold portion interaction groupK
  dsimp only
  split
  · next s => rw [h.scale s w];ring
  · ring

lemma Marks.weight (h : Marks m u x y z k) (w : chart m u i j=g) :
    0 ≤ portion m u g y y (i,j) := by
  simp only [portion,interaction,groupK,grav,w,ite_true]
  rw [mul_assoc,←sq]
  have a := h.mass i
  have b := h.mass j
  have t : 0≤len (u j-u i) := by rw [len,root_real];exact Real.sqrt_nonneg _
  positivity

end Horizon

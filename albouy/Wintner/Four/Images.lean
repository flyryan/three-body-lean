module

public import Four.Physical

/-! Propagating a symmetry of relative positions and velocities.
All permutations are fixed in time. The translation may have constant velocity. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {u : ℝ}
    {σ : Equiv.Perm ι} {L : V ℝ} {b : Bool}

def image (σ : Equiv.Perm ι) (L : V ℝ) (b : Bool) (z : V ℝ) (q : Row ι ℝ) :=
  fun i => z + move L b (q (σ i))

theorem image_force (hm : ∀ i, m (σ i) = m i) (L z : V ℝ) (b : Bool)
    (q : Row ι ℝ) (i : ι) :
    force m (image σ L b z q) i = move L b (force m q (σ i)) := by
  change _ = linearMove L b (force m q (σ i))
  rw [force,force]
  conv_rhs => rw [← Equiv.sum_comp σ,map_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [image,add_sub_add_left_eq_sub,←move_sub,move_length,hm]
  rw [map_smul]
  rfl

theorem Physical.image (p : Physical m I q v) (hm : ∀ i, m (σ i) = m i)
    (L : V ℝ) (b : Bool) (x y : V ℝ) (u : ℝ) :
    Physical m I (fun t => Four.image σ L b (x + (t-u) • y) (q t))
      (fun t => Four.image σ L b y (v t)) := by
  refine ⟨p.mass,p.open_time,p.interval,?_,?_,?_⟩
  · intro t h i j ne g
    exact p.apart t h _ _ (σ.injective.ne ne) (move_inj L b (add_left_cancel g))
  · intro t h
    apply hasDerivAt_pi.mpr
    intro i
    have d : HasDerivAt (fun t => x+(t-u) • y) y t := by
      simpa only [one_smul] using (((hasDerivAt_id' t).sub_const u).smul_const y).const_add x
    exact d.add ((linearMove L b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mp (p.first t h) (σ i)))
  intro t h
  apply hasDerivAt_pi.mpr
  intro i
  rw [image_force hm]
  exact ((linearMove L b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mp (p.second t h) (σ i))).const_add y

def Linked (σ : Equiv.Perm ι) (L : V ℝ) (b : Bool) (q : Row ι ℝ) :=
  ∀ i j, q i-q j = move L b (q (σ i)-q (σ j))

omit [Fintype ι] in
theorem linked_image {x : Row ι ℝ} (h : Linked σ L b x) (k : ι) :
    x = image σ L b (x k - move L b (x (σ k))) x := by
  funext i
  have e := h i k
  rw [move_sub] at e
  unfold image
  rw [show x k - move L b (x (σ k)) + move L b (x (σ i)) =
    (move L b (x (σ i)) - move L b (x (σ k))) + x k by abel]
  exact sub_eq_iff_eq_add.mp e

omit [Fintype ι] in
theorem of_image {x : Row ι ℝ} {z : V ℝ} (h : x = image σ L b z x) : Linked σ L b x := by
  intro i j
  calc
    _ = image σ L b z x i - image σ L b z x j :=
      congrArg₂ (· - ·) (congrFun h i) (congrFun h j)
    _ = _ := by simp only [image,add_sub_add_left_eq_sub,move_sub]

theorem Physical.propagate (p : Physical m I q v) (hu : u ∈ I) (k : ι)
    (hm : ∀ i, m (σ i) = m i) (x : Linked σ L b (q u)) (y : Linked σ L b (v u)) :
    ∀ t∈I, Linked σ L b (q t) ∧ Linked σ L b (v t) := by
  have h := p.unique (p.image hm L b (q u k - move L b (q u (σ k)))
    (v u k - move L b (v u (σ k))) u) hu
    (by rw [sub_self,zero_smul,add_zero];exact linked_image x k) (linked_image y k)
  exact fun t ht => ⟨of_image (h t ht).1,of_image (h t ht).2⟩

end Four

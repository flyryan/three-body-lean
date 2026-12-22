module

public import FirstMiddle.Sides

/-! # The two diagonal Jacobi rates

Write x′ = A x + B y and y′ = k B x + C y. Each diagonal rate satisfies
a strict Riccati inequality. Once A is negative, the triangle has less than
−1/A units of time before it ceases to be a triangle.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section
variable {M : Masses} {Q V : Bodies E} {T t : ℝ} {q v : ℝ → Bodies E}

def coeff (a b u : E) := (‖b‖^2*⟪u,a⟫-⟪a,b⟫*⟪u,b⟫)/area2 a b

lemma swap_area (a b : E) : area2 b a = area2 a b := by
  rw [area2,area2,real_inner_comm b a,mul_comm]

lemma recover {a b : E} (h : 0 < area2 a b) (A B : ℝ) :
    coeff a b (A • a+B • b) = A := by
  rw [coeff,div_eq_iff h.ne']
  simp only [area2,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm b a]
  ring

lemma recover_other {a b : E} (h : 0 < area2 a b) (A B : ℝ) :
    coeff b a (A • a+B • b) = B := by
  rw [add_comm]
  exact recover (by rwa [swap_area]) _ _

def A (M : Masses) (Q V : Bodies E) := coeff (x Q) (y M Q) (x V)
def B (M : Masses) (Q V : Bodies E) := coeff (y M Q) (x Q) (x V)
def C (M : Masses) (Q V : Bodies E) := coeff (y M Q) (x Q) (y M V)

lemma components_eq (hq : triangle Q) (hs : ∀ u w, M.angular Q V u w = 0) :
    x V = A M Q V • x Q + B M Q V • y M Q ∧
    y M V = (mass M * B M Q V) • x Q + C M Q V • y M Q := by
  obtain ⟨a,b,c,hx,hy⟩ := resolved hq hs
  have h := positive M hq
  rw [A,B,C,hx,hy,recover h,recover_other h,recover_other h]
  exact ⟨rfl,rfl⟩

lemma Drop.resolve (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    x (v t) = A M (q t) (v t) • x (q t) + B M (q t) (v t) • y M (q t) ∧
    y M (v t) = (mass M * B M (q t) (v t)) • x (q t) + C M (q t) (v t) • y M (q t) :=
  components_eq (H.rank t ht) (H.no_spin ht)

lemma resolves (H : Segment M T q v) (ht : t ∈ Ioo 0 T) :
    x (v t) = A M (q t) (v t) • x (q t) + B M (q t) (v t) • y M (q t) ∧
    y M (v t) = (mass M * B M (q t) (v t)) • x (q t) + C M (q t) (v t) • y M (q t) :=
  components_eq (H.rank t (Ioo_subset_Ico_self ht)) (H.spin t ht)

lemma impulse_eq (M : Masses) (hq : triangle Q) (V : Bodies E) :
    impulse M Q V = B M Q V * Real.sqrt (area2 (x Q) (y M Q)) := by
  have ha := positive M hq
  have hh := Real.sqrt_pos.mpr ha
  rw [impulse,momentum,B,coeff,turn,swap_area (x Q) (y M Q),real_inner_comm (y M Q) (x Q)]
  field_simp
  rw [Real.sq_sqrt ha.le]

lemma coeff_diff {f g h : ℝ → E} (df : DifferentiableAt ℝ f t)
    (dg : DifferentiableAt ℝ g t) (dh : DifferentiableAt ℝ h t)
    (hp : 0 < area2 (f t) (g t)) :
    DifferentiableAt ℝ (fun s => coeff (f s) (g s) (h s)) t := by
  exact (((dg.norm_sq ℝ).mul (dh.inner ℝ df)).sub
    ((df.inner ℝ dg).mul (dh.inner ℝ dg))).div
    (((df.norm_sq ℝ).mul (dg.norm_sq ℝ)).sub ((df.inner ℝ dg).pow 2)) hp.ne'

lemma rates_at (hq : triangle (q t)) (hs : HasDerivAt q (v t) t)
    (ha : HasDerivAt v (M.accel (q t)) t) :
    DifferentiableAt ℝ (fun s => A M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => B M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => C M (q s) (v s)) t := by
  obtain ⟨a,b⟩ := axes_deriv M hs
  obtain ⟨u,w⟩ := axes_deriv M ha
  have hp := positive M hq
  exact ⟨coeff_diff a.differentiableAt b.differentiableAt u.differentiableAt hp,
    coeff_diff b.differentiableAt a.differentiableAt u.differentiableAt (by rwa [swap_area]),
    coeff_diff b.differentiableAt a.differentiableAt w.differentiableAt (by rwa [swap_area])⟩

lemma Drop.coefficients (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (fun s => A M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => B M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => C M (q s) (v s)) t :=
  rates_at (H.rank t ht) (H.speed t ht) (H.newton t ht)

def crossForce (M : Masses) (Q : Bodies E) :=
  -M.G*M.total/(M.m₂+M.m₃) *
    (M.m₂*(‖Q.2.1-Q.1‖^3)⁻¹+M.m₃*(‖Q.2.2-Q.1‖^3)⁻¹)

theorem apex_accel (M : Masses) (Q : Bodies E) :
    y M (M.accel Q) = crossForce M Q • y M Q + (mass M * force M Q) • x Q := by
  have h := add_pos M.h₂ M.h₃
  have hh := M.h₁
  unfold crossForce force mass Masses.total y x rightGap Masses.accel pull
  match_scalars <;> field_simp <;> ring

lemma force_signs (M : Masses) (hq : triangle Q) :
    along M Q < 0 ∧ crossForce M Q < 0 := by
  obtain ⟨ha,hb,hc⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have hi : 0 < (‖x Q‖^3)⁻¹ := inv_pos.mpr (pow_pos hb 3)
  have hj : 0 < (‖Q.2.1-Q.1‖^3)⁻¹ := inv_pos.mpr (pow_pos ha 3)
  have hk : 0 < (‖Q.2.2-Q.1‖^3)⁻¹ := inv_pos.mpr (pow_pos hc 3)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have ht := M.total_pos
  unfold along crossForce
  constructor
  · rw [neg_mul]
    exact neg_lt_zero.mpr (by positivity)
  rw [neg_mul,neg_div,neg_mul]
  exact neg_lt_zero.mpr (by positivity)

/-- When side 2-3 is shortest and side 1-3 longest, the two diagonal
accelerations are strictly ordered under a one-sided mass condition. -/
theorem force_gap (hm : M.m₁ ≤ M.m₃) (hq : triangle Q)
    (ha : d23 Q < d12 Q) (hc : d12 Q ≤ d13 Q) : along M Q < crossForce M Q := by
  obtain ⟨ha',hb',hc'⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have l : ‖Q.2.2-Q.2.1‖ < ‖Q.2.1-Q.1‖ :=
    lt_of_pow_lt_pow_left₀ 2 ha'.le ha
  have w : ‖Q.2.1-Q.1‖ ≤ ‖Q.2.2-Q.1‖ :=
    le_of_sq_le_sq hc hc'.le
  have h₁ : 0 < (‖Q.2.2-Q.2.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹ :=
    sub_pos.mpr ((inv_lt_inv₀ (pow_pos ha' 3) (pow_pos hb' 3)).mpr
      (pow_lt_pow_left₀ l hb'.le (by decide)))
  have h₂ : 0 ≤ (‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.1‖^3)⁻¹ :=
    sub_nonneg.mpr ((inv_le_inv₀ (pow_pos hc' 3) (pow_pos ha' 3)).mpr
      (pow_le_pow_left₀ ha'.le w 3))
  have hh : 0 < M.total*M.m₃-M.m₁*M.m₂ := by
    unfold Masses.total
    linarith only [mul_le_mul_of_nonneg_right hm M.h₂.le,mul_pos M.h₁ M.h₃,sq_pos_of_pos M.h₃]
  have hp := add_pos M.h₂ M.h₃
  have h : 0 < M.G/(M.m₂+M.m₃) *
      ((M.m₂+M.m₃)^2*((‖Q.2.2-Q.2.1‖^3)⁻¹-(‖Q.2.1-Q.1‖^3)⁻¹) +
       (M.total*M.m₃-M.m₁*M.m₂)*((‖Q.2.1-Q.1‖^3)⁻¹-(‖Q.2.2-Q.1‖^3)⁻¹)) :=
    mul_pos (div_pos M.grav hp)
      (add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hp) h₁) (mul_nonneg hh.le h₂))
  apply sub_pos.mp
  convert! h using 1
  unfold along crossForce Masses.total x rightGap
  field_simp
  ring

end

section
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E}

lemma diagonal_rate {f g u : ℝ → E} {a b : ℝ → ℝ} {c d p l : ℝ}
    (df : HasDerivAt f (u t) t)
    (dg : HasDerivAt g (c • f t + d • g t) t)
    (du : HasDerivAt u (p • f t + l • g t) t)
    (da : DifferentiableAt ℝ a t) (db : DifferentiableAt ℝ b t)
    (he : ∀ᶠ r in 𝓝 t, u r = a r • f r + b r • g r)
    (hp : 0 < area2 (f t) (g t)) :
    HasDerivAt a (p-a t^2-b t*c) t := by
  have hd := (da.hasDerivAt.smul df).add (db.hasDerivAt.smul dg)
  have hu := du.unique (hd.congr_of_eventuallyEq he)
  rw [he.self_of_nhds] at hu
  have h : p • f t + l • g t = (deriv a t+a t^2+b t*c) • f t +
      (deriv b t+a t*b t+b t*d) • g t := by
    rw [hu]
    module
  have hw := congrArg (coeff (f t) (g t)) h
  rw [recover hp,recover hp] at hw
  rw [show p-a t^2-b t*c = deriv a t by linarith only [hw]]
  exact da.hasDerivAt

variable (H : Segment M T q v)
include H

theorem base_riccati (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => A M (q u) (v u))
      (along M (q t)-A M (q t) (v t)^2-mass M*B M (q t) (v t)^2) t := by
  have hc := Ioo_subset_Ico_self ht
  obtain ⟨dx,dy⟩ := axes_deriv M (H.speed t ht)
  have du := (axes_deriv M (H.newton t ht)).1
  rw [accel] at du
  rw [(resolves H ht).2] at dy
  obtain ⟨da,db,_⟩ := rates_at (H.rank t hc) (H.speed t ht) (H.newton t ht)
  convert! diagonal_rate (u := fun r => x (v r)) dx dy du da db ?_ (positive M (H.rank t hc)) using 1
  · ring
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (resolves H hr).1

theorem apex_riccati (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun u => C M (q u) (v u))
      (crossForce M (q t)-C M (q t) (v t)^2-mass M*B M (q t) (v t)^2) t := by
  have hc := Ioo_subset_Ico_self ht
  obtain ⟨dx,dy⟩ := axes_deriv M (H.speed t ht)
  have du := (axes_deriv M (H.newton t ht)).2
  rw [apex_accel] at du
  rw [(resolves H ht).1,add_comm] at dx
  obtain ⟨_,db,dc⟩ := rates_at (H.rank t hc) (H.speed t ht) (H.newton t ht)
  have db' : DifferentiableAt ℝ (fun r => mass M*B M (q r) (v r)) t :=
    db.const_mul _
  convert! diagonal_rate (u := fun r => y M (v r)) dy dx du dc db' ?_ (by rw [swap_area];exact positive M (H.rank t hc)) using 1
  · ring
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact (resolves H hr).2.trans (add_comm _ _)

end

/-! ## Time bound for a scalar Riccati inequality -/

def Expires (a : ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn a (Ico 0 T) ∧
    ∀ t ∈ Ioo 0 T, ∃ d : ℝ, HasDerivAt a d t ∧ d < -(a t)^2

namespace Expires
variable {a : ℝ → ℝ} {r s t T : ℝ} (H : Expires a T)
include H

theorem decreases : StrictAntiOn a (Ico 0 T) := by
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _) H.1
  rw [interior_Ico]
  intro u hu
  obtain ⟨d,hd,he⟩ := H.2 u hu
  rw [hd.deriv]
  exact he.trans_le (neg_nonpos.mpr (sq_nonneg _))

theorem clock_decreases (hs : s ∈ Ico 0 T) (ha : a s < 0) :
    StrictAntiOn (fun u => u-(a u)⁻¹) (Ico s T) := by
  have sub : Ico s T ⊆ Ico 0 T := Ico_subset_Ico_left hs.1
  have hn (u : ℝ) (hu : u ∈ Ico s T) : a u < 0 :=
    (H.decreases.antitoneOn hs (sub hu) hu.1).trans_lt ha
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
    (continuousOn_id.sub ((H.1.mono sub).inv₀ (fun u hu => (hn u hu).ne)))
  rw [interior_Ico]
  intro u hu
  obtain ⟨d,hd,he⟩ := H.2 u ⟨hs.1.trans_lt hu.1,hu.2⟩
  have hw := (hn u (Ioo_subset_Ico_self hu)).ne
  have hh : HasDerivAt (fun w => w-(a w)⁻¹) (1-(-d/(a u)^2)) u :=
    (hasDerivAt_id' u).sub (hd.inv hw)
  change deriv (fun w => w-(a w)⁻¹) u < 0
  rw [hh.deriv,sub_neg,lt_div_iff₀ (sq_pos_of_ne_zero hw)]
  linarith only [he]

theorem weak_deadline (hs : s ∈ Ico 0 T) (ha : a s < 0) : T ≤ s-(a s)⁻¹ := by
  apply le_of_forall_lt
  intro t ht
  rcases le_or_gt t s with h|h
  · exact h.trans_lt (by linarith only [inv_lt_zero.mpr ha])
  have hh := (H.decreases hs ⟨hs.1.trans h.le,ht⟩ h).trans ha
  exact (show t < t-(a t)⁻¹ by linarith only [inv_lt_zero.mpr hh]).trans
    (H.clock_decreases hs ha (left_mem_Ico.mpr hs.2) ⟨h.le,ht⟩ h)

theorem deadline (hs : s ∈ Ico 0 T) (ha : a s < 0) : T < s-(a s)⁻¹ := by
  obtain ⟨t,h,h'⟩ := exists_between hs.2
  have ht : t ∈ Ico 0 T := ⟨hs.1.trans h.le,h'⟩
  exact (H.weak_deadline ht ((H.decreases hs ht h).trans ha)).trans_lt
    (H.clock_decreases hs ha (left_mem_Ico.mpr hs.2) ⟨h.le,h'⟩ h)

end Expires

variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

lemma coeff_cont {f g h : ℝ → E} {S : Set ℝ} (cf : ContinuousOn f S)
    (cg : ContinuousOn g S) (ch : ContinuousOn h S) (hp : ∀ t ∈ S, 0 < area2 (f t) (g t)) :
    ContinuousOn (fun s => coeff (f s) (g s) (h s)) S :=
  (((cg.norm.pow 2).mul (ch.inner (𝕜 := ℝ) cf)).sub
    ((cf.inner (𝕜 := ℝ) cg).mul (ch.inner (𝕜 := ℝ) cg))).div
    (((cf.norm.pow 2).mul (cg.norm.pow 2)).sub ((cf.inner (𝕜 := ℝ) cg).pow 2))
    (fun u hu => (hp u hu).ne')

lemma axes_cont (M : Masses) {S : Set ℝ} (hq : ContinuousOn q S) :
    ContinuousOn (fun u => x (q u)) S ∧ ContinuousOn (fun u => y M (q u)) S := by
  have hx := hq.snd.snd.sub hq.snd.fst
  exact ⟨hx,((hq.fst.sub hq.snd.fst).const_smul _).sub (hx.const_smul _)⟩

theorem two_clocks (H : Segment M T q v) :
    Expires (fun u => A M (q u) (v u)) T ∧ Expires (fun u => C M (q u) (v u)) T := by
  obtain ⟨hx,hy⟩ := axes_cont M H.positions
  obtain ⟨hv,hw⟩ := axes_cont M H.velocities
  have hp (u : ℝ) (hu : u ∈ Ico 0 T) := positive M (H.rank u hu)
  have hh (u : ℝ) := mul_nonneg (mass_pos M).le (sq_nonneg (B M (q u) (v u)))
  refine ⟨⟨coeff_cont hx hy hv hp,?_⟩,
    ⟨coeff_cont hy hx hw (fun u hu => by rw [swap_area]; exact hp u hu),?_⟩⟩
  · intro u hu
    refine ⟨_,base_riccati H hu,?_⟩
    linarith only [(force_signs M (H.rank u (Ioo_subset_Ico_self hu))).1,hh u]
  intro u hu
  refine ⟨_,apex_riccati H hu,?_⟩
  linarith only [(force_signs M (H.rank u (Ioo_subset_Ico_self hu))).2,hh u]

theorem Drop.rates_negative (H : Drop M T q v) (ht : t ∈ Ioc 0 T) :
    A M (q t) (v t) < 0 ∧ C M (q t) (v t) < 0 := by
  have ha : StrictAntiOn (fun u => A M (q u) (v u)) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (H.coefficients hu).1.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,hd,hh⟩ := (two_clocks H.segment).1.2 u hu
    rw [hd.deriv]
    exact hh.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have hc : StrictAntiOn (fun u => C M (q u) (v u)) (Icc 0 T) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun u hu => (H.coefficients hu).2.2.continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro u hu
    obtain ⟨_,hd,hh⟩ := (two_clocks H.segment).2.2 u hu
    rw [hd.deriv]
    exact hh.trans_le (neg_nonpos.mpr (sq_nonneg _))
  have h₀ := left_mem_Icc.mpr H.time.le
  have hh := Ioc_subset_Icc_self ht
  simpa [H.rest,A,C,coeff,y,x,rightGap] using
    And.intro (ha h₀ hh ht.1) (hc h₀ hh ht.1)

/-- Use any positive-time observation of a release to bound the end of
every regular noncollinear continuation. -/
theorem Drop.deadline (H : Drop M T q v) (ht : t ∈ Ioc 0 T) :
    T < t-(A M (q t) (v t))⁻¹ := by
  have ha := (H.rates_negative ht).1
  rcases ht.2.eq_or_lt with he|he
  · linarith only [he,inv_lt_zero.mpr ha]
  exact (two_clocks H.segment).1.deadline ⟨ht.1.le,he⟩ ha

end ThreeBody.Release

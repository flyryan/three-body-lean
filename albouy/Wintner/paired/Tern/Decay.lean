module

public import Tern.Back

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

variable [Fintype ι] {T:ℝ}

lemma Aligned.small (e:Aligned π Z b q o i):
    ∀ᶠ s:ℝ in atTop,Bounds π Z b q o i 1 s:=by
  have y : ∀ᶠ s:ℝ in atTop,∀ l r, ‖defect π Z b (q (s^3)) l r‖ ≤ 1:=by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro r
    exact (e.1 l r).norm.eventually_le_const (by norm_num)
  have z:=e.2.norm.eventually_le_const (show ‖(0:V ℝ)‖<(1:ℝ) by norm_num)
  filter_upwards [y,z,eventually_gt_atTop (0:ℝ)] with s a u h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos h] at u
  exact ⟨a,u⟩

/-- One common threshold for the initial bound and every improvement. -/
structure Ray (m:ι→ℝ) (I:Set ℝ) (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool)
    (q:ℝ→Row ι ℝ) (o i:ι) (T:ℝ):Prop where
  low : 1≤T
  domain : ∀ s≥T,s^3∈I
  init : ∀ s≥T,Bounds π Z b q o i 1 s
  step : ∀ s≥T,∀ D,Bounds π Z b q o i D s → ∀ l r,
    ‖defect π Z b (Four.force m (q (s^3))) l r‖≤D/(3*s^7)

lemma ray_exists (p:Exterior m I q v u) (d:Twins m u o i j k π b)
    (e:Aligned π Z b q o i)
    (a:StudyView m u o i q v Z W N A):
    ∃ T:ℝ, Ray m I π Z b q o i T:=by
  obtain ⟨T,h⟩:= eventually_atTop.mp
    ((eventually_ge_atTop (1:ℝ)).and ((Skiff.clock.eventually p.late).and
      (e.small.and (contraction_force p d e a))))
  exact ⟨T,(h T le_rfl).1,fun s hs=>(h s hs).2.1,fun s hs=>(h s hs).2.2.1,
    fun s hs=>(h s hs).2.2.2⟩

lemma Ray.improve (g:Ray m I π Z b q o i T) (p:Physical m I q v)
    (e:Aligned π Z b q o i) (hd:0≤D) (r:∀ s≥T,Bounds π Z b q o i D s):
    ∀ s≥T,Bounds π Z b q o i (3*D/4) s:=by
  have hT:0<T:=zero_lt_one.trans_le g.low
  have u (l r':ι):∀ s≥T,‖defect π Z b (q (s^3)) l r'‖ ≤ (3*D/4)/s:=by
    exact match_edge (x:=fun t=>defect π Z b (q t) l r')
      (y:=fun t=>defect π Z b (v t) l r')
      (z:=fun t=>defect π Z b (Four.force m (q t)) l r') hT
      (fun s hs=>defect_deriv (v:=v) (p.first _ (g.domain s hs)) _ _ _ _ _)
      (fun s hs=>defect_deriv (v:=fun t=>Four.force m (q t))
        (p.second _ (g.domain s hs)) _ _ _ _ _)
      (fun s hs=>g.step s hs D (r s hs) l r') (e.1 l r') hd
  intro s hs
  constructor
  · exact fun l r'=>(u l r' s hs).trans (div_le_self (by positivity) (g.low.trans hs))
  exact (le_div_iff₀' (hT.trans_le hs)).mp (u o i s hs)

lemma Ray.equal (g:Ray m I π Z b q o i T) (p:Physical m I q v)
    (e:Aligned π Z b q o i) :
    ∀ s≥T,∀ l r,defect π Z b (q (s^3)) l r=0:=by
  have u (n:ℕ):∀ s≥T,Bounds π Z b q o i ((3/4:ℝ)^n) s:=by
    induction n with
    | zero => simpa only [pow_zero] using g.init
    | succ n h =>
      rw [show (3/4:ℝ)^(n+1)=3*(3/4:ℝ)^n/4 by rw [pow_succ];ring]
      exact g.improve p e (by positivity) h
  intro s hs l r
  apply norm_le_zero_iff.mp
  exact ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ)≤3/4) (by norm_num))
    (Eventually.of_forall (fun n=>(u n s hs).outer l r))

end Tern

module

public import Tide.Primitive

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

variable {f g : ℝ → ℂ} {p : ℤ} {A : ℂ}

lemma bounded_endpoint (h : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (g x) x)
    (d : Tendsto g (𝓝[>] 0) (𝓝 A)) : ∃ L, Tendsto f (𝓝[>] 0) (𝓝 L) := by
  refine CompleteSpace.complete (f:=Filter.map f (𝓝[>] 0)) ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance,?_⟩
  intro e he
  let K := ‖A‖+1
  have kp : 0<K := by unfold K; positivity
  obtain ⟨r,hr,o⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.and (d.norm.eventually (gt_mem_nhds (show ‖A‖ < K by unfold K; linarith))))
  let m := min r (e/K)
  have mp : 0<m := lt_min hr (div_pos he kp)
  refine ⟨f '' Ioo 0 m,image_mem_map (Ioo_mem_nhdsGT mp),?_⟩
  have k (x) (a : x∈Ioo 0 m) (y) (b : y∈Ioo 0 m) (j : x≤y) :
      dist (f x) (f y) < e := by
    have w : Icc x y ⊆ Ioo 0 r := fun _ v=>⟨a.1.trans_le v.1,
      (v.2.trans_lt b.2).trans_le (min_le_left _ _)⟩
    have l := fence (f:=f) (g:=g) (B:=fun z=>K*z) (B':=fun _=>K)
      j (fun _ i=>(o (w i)).1)
      (fun z _=>by simpa using (hasDerivAt_id' z).const_mul K)
      (fun _ i=>(o (w i)).2.le)
    rw [dist_comm,dist_eq_norm]
    have p := lt_div_iff₀ kp |>.mp (b.2.trans_le (min_le_right r (e/K)))
    have v := mul_pos kp a.1
    linarith
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩
  rcases le_total x y with j|j
  · exact k _ a _ b j
  rw [dist_comm]
  exact k _ b _ a j

@[simp] lemma ray_zero (f : ℝ → ℂ) : Ray 0 f=f := by ext; simp [Ray]

lemma lead_const (h : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (g x) x)
    (d : Leading 0 g A) : ∃ L, Leading 0 f L := by
  simpa [Leading] using bounded_endpoint h (A:=A) (by simpa [Leading] using d)

lemma lead_high (h : ∀ᶠ x in 𝓝[>] (0:ℝ), HasDerivAt f (g x) x)
    (hp : 0<p) (d : Leading (p+1) g A) : ∃ L, Leading p f L := by
  let C : ℂ := A/(-p)
  have nz : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  have c : (-p:ℂ)*C=A := by rw [show C=A/(-p) by rfl,mul_div_cancel₀ _ (neg_ne_zero.mpr nz)]
  let r (x : ℝ) := (x:ℂ)^(-p)*C
  let v (x : ℝ) := (x:ℂ)^(-(p+1))*A
  have hv {x : ℝ} (k : 0<x) : HasDerivAt r (v x) x := by
    convert ((hasDerivAt_zpow (-p) x (.inl k.ne')).ofReal_comp).mul_const C using 1
    · funext y
      simp [r]
    simp only [v,Complex.ofReal_mul,Complex.ofReal_zpow,Complex.ofReal_neg,Complex.ofReal_intCast,
      Int.cast_neg,show -p-1=-(p+1) by ring]
    rw [mul_right_comm,←c]
    ring
  have l : Leading (p+1) v A := by
    apply (tendsto_const_nhds (x:=A)).congr'
    filter_upwards [self_mem_nhdsWithin] with x (k:0<x)
    simp only [Ray,v]
    rw [←mul_assoc,←zpow_add₀ (Complex.ofReal_ne_zero.mpr k.ne'),add_neg_cancel,
      zpow_zero,one_mul]
  have small' : Leading p (fun t=>f t-r t) 0 := by
    refine small (g:=fun t=>g t-v t) ?_ hp ?_
    · filter_upwards [h,self_mem_nhdsWithin] with x u (k:0<x)
      exact u.sub (hv k)
    have y := (show Tendsto _ _ _ from d).sub (show Tendsto _ _ _ from l)
    rw [sub_self] at y
    exact y.congr (fun x=>by simp [Ray,mul_sub])
  refine ⟨C,?_⟩
  have y := (show Tendsto _ _ _ from small').add_const C
  rw [zero_add] at y
  apply y.congr'
  filter_upwards [self_mem_nhdsWithin] with x (k:0<x)
  simp only [Ray,r]
  rw [mul_sub,←mul_assoc,←zpow_add₀ (Complex.ofReal_ne_zero.mpr k.ne'),
    add_neg_cancel,zpow_zero,one_mul,sub_add_cancel]

end Tide

module

public import ThreeBody.JacobiForce

/-! # Riccati equations on a noncollinear segment with zero angular momentum -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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

end ThreeBody.Release

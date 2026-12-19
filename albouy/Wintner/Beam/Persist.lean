module

public import Beam.Stability

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
variable {L : Grid ι} {Y : ι → ℝ} {W : Row ι ℝ}

theorem lock (s : Separate m I q v u) (base : L.res u=0)
    (inv : ∀ W : Row ι ℝ,L.res W=0 → L.res (force m W)=0)
    (h : Tendsto (fun t=>L.res (q t)) atTop (𝓝 0)) :
    ∀ᶠ t in atTop,L.res (q t)=0 := by
  have g := (L.res.continuous.tendsto u).comp s.speeds
  rw [base] at g
  obtain ⟨D,d,l⟩ := lipschitz base inv s
  have h₁ := h.norm.eventually (gt_mem_nhds (show ‖(0:Row ι ℝ)‖<1 by simp))
  obtain ⟨B,k⟩ := eventually_atTop.mp
    (((l.and s.late).and h₁).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (2*D))))
  obtain ⟨bp,dr⟩ := (k B le_rfl).2
  have p : ∀ t≥B, t∈I := fun t e => (k t e).1.1.2
  have j := shrink (fun t => ‖L.res (q t)‖) bp dr (fun _ _=>norm_nonneg _)
    (fun t e=>(k t e).1.2.le) (by
      intro a ha b t r
      have f := div_nonneg (mul_nonneg d ha) (bp.trans_le r).le
      rw [pi_norm_le_iff_of_nonneg f]
      intro i
      rw [pi_norm_le_iff_of_nonneg f]
      intro j
      rw [Real.norm_eq_abs]
      refine (two_steps (q:=fun t=>L.res (q t) i j) (v:=fun t=>L.res (v t) i j) bp
        (mul_nonneg d ha) ?_ ?_ (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j)
        (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g i) j) t r).2
      · exact fun t e=> hasDerivAt_pi.mp (hasDerivAt_pi.mp
          (L.res.hasFDerivAt.comp_hasDerivAt t (s.run.first t (p t e))) i) j
      intro t e
      exact ⟨_,hasDerivAt_pi.mp (hasDerivAt_pi.mp
        (L.res.hasFDerivAt.comp_hasDerivAt t (s.run.second t (p t e))) i) j,
          (coordinates_norm _ i j).trans ((k t e).1.1.1.trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (b t e) d)
              (pow_nonneg (bp.trans_le e).le _)))⟩)
  exact (eventually_ge_atTop B).mono fun t e=>norm_eq_zero.mp (j t e)

theorem confined (s : Separate m I q v u) (h : ∀ᶠ t in atTop,L.res (q t)=0) :
    Chords.LocalAffine I q := by
  obtain ⟨T,w⟩ := eventually_atTop.mp h
  obtain ⟨u,e,f⟩ := (s.late.and (eventually_gt_atTop T)).exists
  exact ⟨u,e,L.p,L.r,(lt_mem_nhds f).mono fun t p=>((L.fixed _).mp (w t p.le)).placed⟩

end Beam

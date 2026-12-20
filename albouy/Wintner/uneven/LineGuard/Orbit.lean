module

public import LineGuard.Ledger

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
lemma Oblique.script (hc : Central m I q v u b ν) (flat : ∀ᶠ t in atTop, leanOn (q t))
    (fr : Oblique u b x y z σ α β γ j₂ j₃)
    (e : Portrait (axis b 0 y) j₂ j₃ c p δ t) :
    let ρ:=σ/c
    ∃ J P L N, Ledger (mass m) j₂ j₃ (rate m ν σ) (ρ*factor m/|σ|^3) β δ t p ((ρ*γ)^2) J P L N := by
  let k := date ν σ α β c p
  let ρ:=σ/c
  have g : ρ*γ≠0 := mul_ne_zero (div_ne_zero fr.ne e.nz) fr.positive.ne'
  obtain ⟨X,a⟩ := hc.collect 0 k
  obtain ⟨R,yR⟩ := hc.radii 0 k
  have plane := a.plane (reading_flat flat hc.pos 0 k) id x y z
  refine ⟨red ρ (|σ|^3) R,magnify ρ σ⁻¹ (project X x),
    magnify ρ σ⁻¹ (project X y),magnify ρ (σ⁻¹/(ρ*γ)) (project X z),
    ?_,?_,?_,fr.toGraded.red hc yR ρ,
    fun i j d => metric_law ρ g fr.ne (hc.inverse a yR fr.orthogonal d),
    tri_scaled _ _ _ _ _ _ _ _ plane⟩
  · have t1 := scaled_mass (hc.run.mass 0) fr.ne (hc.columns 0 k a yR x) (σ/c) σ⁻¹
    unfold k at t1
    rw [fr.axis_eq,fr.across e ν] at t1
    exact t1
  · have t2 := scaled_mass (hc.run.mass 0) fr.ne (hc.columns 0 k a yR y) (σ/c) σ⁻¹
    rw [fr.sideways e ν k] at t2
    simpa only [fun i => (fr.initial i).1,mul_zero] using t2
  · have t3 := scaled_mass (hc.run.mass 0) fr.ne (hc.columns 0 k a yR z) (σ/c) (σ⁻¹/(σ/c*γ))
    rw [fr.above e ν k] at t3
    simpa only [fun i => (fr.initial i).2,mul_zero] using t3


structure Family (μ : Label→ℝ) (j₂ j₃ l a β δ t p g : ℝ) : Prop where
  scale : a≠0
  sign : 0≤β
  depth : δ≠0 ∨ t≠0
  cross : g≠0
  data : ∀ s : ℝ, s≠0 → ∃ J P L N,
    Ledger μ j₂ j₃ l (s*a) β (s*δ) (s*t) (s*p) ((s*g)^2) J P L N

lemma Family.adjust {l a g : ℝ} (h : Family m j₂ j₃ l a β δ t p g) {s : ℝ} (e : s≠0) :
    Family m j₂ j₃ l (s*a) β (s*δ) (s*t) (s*p) (s*g) where
  scale := mul_ne_zero e h.scale
  sign := h.sign
  depth := h.depth.imp (mul_ne_zero e) (mul_ne_zero e)
  cross := mul_ne_zero e h.cross
  data r hr := by simpa only [mul_assoc] using h.data (r*s) (mul_ne_zero hr e)

theorem oriented (hc : Central m I q v u b ν) (d : InOrder u j₂ j₃)
    (flat : ∀ᶠ t in atTop, leanOn (q t)) (np : ¬Plane I q) :
    ∃ σ a β δ t p g,
      Balanced (mass m) j₂ j₃ (rate m ν σ) ∧
      Family (mass m) j₂ j₃ (rate m ν σ) a β δ t p g := by
  obtain ⟨x,y,z,σ,α,β,γ,fr⟩:=ordered_frame hc d flat np
  obtain ⟨p,δ,t,w,h⟩:=fr.pose
  have he : 0<factor m := div_pos (hc.run.mass 0) (by norm_num)
  refine ⟨σ,σ*factor m/|σ|^3,β,δ,t,p,σ*γ,fr.toGraded.eq hc.inward,
    div_ne_zero (mul_ne_zero fr.ne he.ne') (pow_ne_zero 3 (abs_ne_zero.mpr fr.ne)),
    fr.sign,w,mul_ne_zero fr.ne fr.positive.ne',fun s hs=>?_⟩
  rw [show s*(σ*factor m/|σ|^3)=σ/s⁻¹*factor m/|σ|^3 by rw [div_inv_eq_mul];ring,
    show s*(σ*γ)=σ/s⁻¹*γ by rw [div_inv_eq_mul];ring]
  exact fr.script hc flat (h s hs)

end LineGuard

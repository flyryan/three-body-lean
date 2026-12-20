module

public import Dune.Series

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
lemma normalized {f : ℝ → ℝ} {g : Profile} (h : Read f (poly g)) :
    Branch g (denom g) (invr g) ∧ Read (fun t => (√(f t))⁻¹) (invr g) := by
  have e : Tendsto f atTop (𝓝 1) := by
    simpa [poly] using h.lim
  have z : 0<(1:ℝ) := zero_lt_one
  have l : Tendsto (fun t => √(f t)) atTop (𝓝 1) := by simpa using e.sqrt
  obtain ⟨d,a⟩ := All.read (f:=fun t => √(f t)) (fun n => (h.all n).root e z)
  obtain ⟨r,b⟩ := All.read (f:=fun t => (√(f t))⁻¹)
    (fun n => (a.all n).inverse l z.ne')
  have br : Branch g d r := by
    refine ⟨?_,tendsto_nhds_unique a.lim l,?_⟩
    · exact ((a.pow 2).congr (g:=f) ((e.eventually (lt_mem_nhds z)).mono fun t p =>
        Real.sq_sqrt (le_of_lt p))).unique h
    · have k := ((a.mul b).congr (g:=fun _ => 1) ((l.eventually_ne z.ne').mono
        (fun _ p => mul_inv_cancel₀ p))).unique (Brine.fixed 1)
      simpa using k
  exact ⟨br.actual,by rw [br.chosen];exact b⟩

lemma normal_branch {q : ℝ → V ℝ} {x a : V ℝ} (h : Tops q (ribbon x a))
    (w : x≠0) :
    Branch (profile x a) (denom (profile x a)) (invr (profile x a)) ∧
    Read (fun t => (len (q t))⁻¹) (pc (len x)⁻¹ * invr (profile x a)) := by
  have d := (Brine.fixed (x ⬝ᵥ x)⁻¹).mul (dot h h)
  rw [ribbon_dot w,←mul_assoc,←map_mul,inv_mul_cancel₀ (dot_pos w).ne',map_one,one_mul] at d
  obtain ⟨a,b⟩ := normalized d
  refine ⟨a,((Brine.fixed (len x)⁻¹).mul b).congr (Eventually.of_forall fun t => ?_)⟩
  simp only [len,root_real,Real.sqrt_mul (inv_nonneg.mpr (dot_pos w).le),Real.sqrt_inv,
    mul_inv_rev,inv_inv]
  have nz := (Real.sqrt_pos.mpr (dot_pos w)).ne'
  rw [mul_comm (√(q t ⬝ᵥ q t))⁻¹,←mul_assoc,inv_mul_cancel₀ nz,one_mul]

end Dune

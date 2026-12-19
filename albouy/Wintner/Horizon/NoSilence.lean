module

public import Horizon.Pressure
public import Horizon.Silence

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

open scoped Classical
variable {m : Label → ℝ} {u b : Row Label ℝ} {n x y z : V ℝ}
  {A B : Kernel ℝ} {i j : Label} {g : Profile} {c k : ℝ}

lemma core_scale {w : V ℝ} (a : ∀ i j, chart m u i j=g → jump x i j=c*jump z i j) :
    core m u w y (tension m u x y) g=c*core m u w y (tension m u z y) g := by
  have d : piece m u (tension m u x y) g=c • piece m u (tension m u z y) g := by
    funext i j
    by_cases e : chart m u i j=g
    · simp only [piece,e,ite_true,tension,a i j e,Pi.smul_apply,smul_eq_mul]
      ring
    simp [piece,e]
  rw [core,core,d,act_kernel,tri_mul₃]

theorem Marks.no_silence {f : V ℝ} (h : Marks m u x y (f-k • x) k)
    (safe : ∀ g∈catalog m u,Branch g (denom g) (invr g)) (l : tri x y f≠0) :
    ¬silent m u x y f (tension m u x y) (tension m u f y) := by
  intro s
  obtain ⟨i,j,e,g₀⟩ := h.active
  have g := listed m u i j
  obtain ⟨v,n,r⟩ := complex_root g₀
  have a := silence_kills safe s g n r
  let t := spine k (chart m u i j)/width k (chart m u i j)
  have X : ∀ d o,chart m u d o=chart m u i j → jump x d o=t * jump (f-k • x) d o :=
    fun _ _ h₀ => h.scale h₀ g₀
  have F : ∀ d o,chart m u d o=chart m u i j →
      jump f d o=(1+k*t)*jump (f-k • x) d o := by
    intro d o t₀
    rw [add_mul,one_mul,mul_assoc,←X _ _ t₀,jump_sub]
    ring
  rw [kernelTest,core_scale X,core_scale X,core_scale F,core_scale F] at a
  have z := factor_upper n r a
  obtain ⟨d,w⟩ := in_line l z.1 z.2
  have p := h.pressure e g₀
  rw [w,overlap_mul,overlap_symm,h.ortho,mul_zero] at p
  exact lt_irrefl _ p

end Horizon

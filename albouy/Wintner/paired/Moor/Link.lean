module

public import Moor.Tide

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
open Skiff Horizon Jetty
variable {ξ η : V ps} {α β γ : ps}
variable [Fintype ι]
variable {X₁ X₂ X₃:Quay.Path}
open Dune
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
variable {r μ s : ℝ}
variable {f₀ g : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
lemma Clear.link (f₁:Clear x ξ) (b:Read (invL x) α) (r:∀ᶠ s in atTop,x s≠0)
    (W:V ℝ) (a:ℝ) : Bare (fun s=>W ⬝ᵥ leg a (x s)) (pc a*α^3*(constV W ⬝ᵥ ξ)):=by
  have e:Cubic (fun s=>x s ⬝ᵥ x s) (ξ ⬝ᵥ ξ) (2*(0:ps)*0) (0^2*0) (correction x):=by
    simpa only [zero_mul,mul_zero,correction] using (f₁.dot f₁).plus_one
  have k:=cube_scale b e (by
    filter_upwards [r] with s h
    rw [←len_sq]
    have l:=(len_pos h).ne'
    unfold invL;field_simp)
  have u:=k.toTriple
  simp only [zero_pow (by decide:2≠0),mul_zero,zero_mul] at u
  have g:Bare (fun s=>a*invL x s^3) (pc a*α^3):=Bare.scale u a
  refine (g.prod (f₁.onto W)).congr ?_
  filter_upwards with s
  rw [leg,dotProduct_smul,smul_eq_mul]
  rfl

def across (q:ℝ→Row ι ℝ) (j k:ι) (W:V ℝ) (t:ℝ) := W ⬝ᵥ leg 1 (Skiff.gap q j k t)

lemma cross_clear (d:Quad u o i j k) (p:Study m I q v u) (W:V ℝ) :
    ∃ α,Bare (across q j k W) α:=by
  have b:=leg_clear p j k
  have e:legLine m u j k q=Skiff.gap q j k:=by
    funext s
    have f (k:ι) : Skiff.home m u q k s=mean m u k (point q s):=(mean_scale _ _ _ _ _).symm
    rw [legLine,f,f,d.swap.unique_mean (p.run.mass _),d.unique_mean (p.run.mass _)]
    rfl
  rw [e] at b
  have n:=sub_ne_zero.mpr (show u k≠u j from d.jk.symm)
  have y:=gap_stroke p j k
  exact ⟨_,b.link (normal_branch y n).2 (y.lim.eventually_ne n) W 1⟩

end Moor

module

public import Tern.Flip

@[expose] public section
noncomputable section
namespace Tern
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
variable {f₀ : ℝ→V ℝ} {σ τ κ χ : ps}
local notation "hh" => (pc (1/2:ℝ))
open Moor
variable {M S J U₀ x₀' : ℝ} {e₁ e₂:Stern.Edge}
variable {l₀ l₃ y₂ y₃ r₂ r₃ : ℝ→ℝ} {π₀ π₁ π₂ π₃ μ₀ μ₁ μ₂ μ₃ : ps}
lemma bare_leg (p:Study m I q v u) (o j:ι) (Z:V ℝ) :
    Bare (pr Z (legLine m u o j q))
      (Jetty.line (Z ⬝ᵥ (u j-u o)) (Z ⬝ᵥ rise m u o j)):=by
  have b:=(leg_clear p o j).onto Z
  rw [ribbon_project] at b
  exact b

lemma bare_normal (p:Study m I q v u) (o j:ι) (b:perpendicular N u) :
    Bare (pr N (legLine m u o j q)) 0:=by
  have w:=bare_leg p o j N
  rw [b j o,normal_rise b,Jetty.line,map_zero,zero_mul,zero_add] at w
  exact w

lemma pair_legs (p:Study m I q v u) (b₀:perpendicular N u)
    (g:Flip a b c (stamp m u o j Z W) (stamp m u o k Z W)):
    ∃ P Q:ps,Pairing (legLine m u o j q) (legLine m u o k q) Z W N c
      (along (stamp m u o j Z W)) (Moor.side (stamp m u o j Z W)) P Q:=by
  have x:Bare (pr Z (legLine m u o k q)) (along (stamp m u o k Z W)):=bare_leg p _ _ _
  have y:Bare (pr W (legLine m u o k q)) (Moor.side (stamp m u o k Z W)):=bare_leg p _ _ _
  have z:=Zip.start (bare_leg p o j Z) ((x.scale c).relabel g.along_eq.symm)
  have w:=Zip.start (bare_leg p o j W) ((y.scale (-c)).relabel g.side_eq.symm)
  exact ⟨_,_,g.sign,z,w,bare_normal p _ _ b₀,bare_normal p _ _ b₀⟩

lemma across_eq (d:Quad u o i j k) (pm:∀ i,0<m i)
    (q:ℝ→Row ι ℝ) (W:V ℝ) (s:ℝ):
    across q j k W s=invL (Skiff.gap q j k) s^3 *
      (pr W (legLine m u o k q) s-pr W (legLine m u o j q) s):=by
  have y (k:ι) : Skiff.home m u q k s=mean m u k (point q s):=(mean_scale _ _ _ _ _).symm
  simp only [across,invL,pr,legLine,y,d.swap.unique_mean (pm _),d.unique_mean (pm _),
      leg,dotProduct_smul,one_mul,smul_eq_mul,←dotProduct_sub,sub_sub_sub_cancel_right,Skiff.gap]

omit [Fintype ι] in
lemma across_neg (q:ℝ→Row ι ℝ) (j k:ι) (W:V ℝ) (s:ℝ):
    across q k j W s= -across q j k W s:=by
  simp only [across,leg,Skiff.gap,len_sub (point q s j) (point q s k),dotProduct_smul,
    smul_eq_mul,dotProduct_sub]
  ring

lemma crossing (d:Quad u o i j k) (pm:∀ i,0<m i)
    (z:Zip (pr W (legLine m u o j q)) (signed c (pr W (legLine m u o k q))) α β)
    (h:c^2=1) (e:Read (invL (Skiff.gap q j k)) γ):
    Zip (across q j k W) (signed c (across q k j W))
      (γ^3*(pc c*α-α)) (-γ^3*(1+pc c)*β):=by
  refine (z.cross h e).same ?_ ?_
  · exact Eventually.of_forall fun s=>(across_eq d pm _ _ _).symm
  filter_upwards with s
  rw [signed,signed,across_neg q j k,across_eq d pm]

end Tern

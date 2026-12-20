module

public import Dune.Double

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
variable [Fintype ι]
def source (m:ι→ℝ) (o i j:ι) (q:ℝ→Row ι ℝ) (Z W:V ℝ) :=
  gradient (Skiff.gap q i j) (Skiff.gap q o j) (scaled (Harbor.edge q o i) Z) W (m j)

lemma joined_tide (g:Quad u o i j k) (m:ι→ℝ) (q:ℝ→Row ι ℝ) :
    ∀ᶠ s in atTop, pull (surround m u o i q) s =
      s • ((toward m (point q s) i j-toward m (point q s) o j)+
        (toward m (point q s) i k-toward m (point q s) o k)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  have h:pull (surround m u o i q) s=
      s • (remote m u o (point q s) i-remote m u o (point q s) o) := by
    rw [point,remote_scale _ _ _ _ _ (pow_pos a 3),remote_scale _ _ _ _ _ (pow_pos a 3),
      ←smul_sub,smul_smul,pull,surround,Harbor.residual]
    congr 1;ring
  rw [h,g.remote_eq,g.remote_eq]
  congr 1;abel

lemma sum_sources (g:Quad u o i j k) (m:ι→ℝ) (q:ℝ→Row ι ℝ) (Z W:V ℝ) :
    ∀ᶠ s in atTop, source m o i j q Z W s+source m o i k q Z W s =
      outer (Harbor.edge q o i) (surround m u o i q) Z W s := by
  filter_upwards [joined_tide g m q] with s h
  rw [outer,h,dotProduct_smul,dotProduct_add,smul_eq_mul,mul_add,add_div]
  rfl

lemma single (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N A) (n:perpendicular N u)
    (a:Stern.Stretch t b c (stamp m u o j Z W)) :
    let e:=stamp m u o j Z W
    Read (source m o i j q Z W)
      (Jetty.line 1 b * Jetty.load e.path e.weight e.a e.x) :=
  (split g p w).load_read w.toView (n _ _) (normal_rise n _ _ _) a.side (m j)

lemma source_safe (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N A) (n:perpendicular N u) :
    Safe (stamp m u o j Z W) :=
  ((gap_stroke p o j).inverse w.toView (n _ _) (normal_rise n _ _ _) (m j)
    (sub_ne_zero.mpr g.jo)).1

lemma assembled (g:Quad u o i j k) (p:Study m I q v u)
    (w:StudyView m u o i q v Z W N A) (n:perpendicular N u)
    (a:Stern.Stretch t b c (stamp m u o j Z W)) (d:Stern.Stretch t b c (stamp m u o k Z W)) :
    Quay.Term (inner m u o i q v Z W N) (stamp m u o j Z W) (stamp m u o k Z W) b := by
  refine ⟨w.tilt,w.radius_data,w.momentum,w.pressure Z,?_⟩
  obtain ⟨D,r⟩:=(w.pressure Z).read
  have h:=((single g p w n a).add (single g.swap p w n d)).congr (sum_sources g m q Z W)
  have y:=h.sub (w.tilt.mul r)
  rw [zero_mul,sub_zero,←mul_add] at y
  exact y

end Dune

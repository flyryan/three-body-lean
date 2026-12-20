module

public import Dune.Sum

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
variable [Fintype ι]
def rise (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) := (-3:ℝ) • (force m u j-force m u o)
def stamp (m:ι→ℝ) (u:Row ι ℝ) (o j:ι) (Z W:V ℝ) :=
  piece Z W (m j) (u j-u o) (rise m u o j)

namespace Quad
variable (g:Quad u o i j k)
include g

theorem influence (m:ι→ℝ) (Z W:V ℝ) :
    Stern.Pull (m o+m i) (len (u k-u j)) (stamp m u o j Z W) (stamp m u o k Z W) := by
  apply PointPull
  simp only [rise,force,g.sum,g.same,sub_self,smul_zero,zero_add,add_zero,
    len_sub (u o) (u j),Stern.base,Stern.cross,piece]
  ext l
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv,inv_pow]
  ring

lemma lens (mass:∀ i,0<m i) (n:Photo Z W N (u j-u o) (u k-u o)) (a:Compatible m u Z) :
    ∃ j₀ u₀ v₀,Stern.Stretch j₀ u₀ v₀ (stamp m u o j Z W) ∧
      Stern.Stretch j₀ u₀ v₀ (stamp m u o k Z W) := by
  apply n.lens _ (mass j) (mass k)
  rw [rise,rise,fit_scale,map_smul,(a o j k g.apex).2,smul_zero]
end Quad

end Dune

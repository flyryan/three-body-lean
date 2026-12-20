module

public import VelocityTriangle.Profile

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

/-- Add a bounded function of compact time to the outer offset.
    Its derivative is not used in estimating distances. -/
def projected (U A B C L Y:Chart) (s:ℝ) (x:Chart) :=
  point U A (B+extra C L s) Y s x

@[simp] lemma scaled_zero : projected U A B C L Y 0 x=U := by
  simp [projected]

lemma projected_cont (U A B C L Y:Chart) (g:Continuous h) :
    Continuous (fun s=> projected U A B C L Y s (h s)) := by
  unfold projected point shift
  have b:Continuous (fun s:ℝ=>s*Real.log s):=Real.continuous_mul_log
  fun_prop

theorem projected_near (A B C L Y:Chart) {M:Set Chart} (w:M∈𝓝 U) :
    ∀ᶠ s in 𝓝 (0:ℝ), ∀ x,‖x‖ ≤ 1 → projected U A B C L Y s x ∈ M := by
  obtain ⟨r,p,b⟩:=Metric.mem_nhds_iff.mp w
  have c : Continuous (fun s:ℝ=> |s|^9 + dist (projected U A B C L Y s 0) U) :=
    (continuous_id'.abs.pow 9).add
      ((projected_cont U A B C L Y continuous_const).dist continuous_const)
  have z := c.tendsto 0
  simp only [abs_zero,zero_pow (by decide : (9:ℕ)≠0),scaled_zero,dist_self,zero_add] at z
  filter_upwards [z.eventually (gt_mem_nhds p)] with s k x e
  exact b (mem_ball.mpr ((point_close U A (B+extra C L s) Y s e).trans_lt k))

def residual (F:Chart→Chart) (U A B C L Y W:Chart) (s:ℝ) (x:Chart) :=
  (s^3)⁻¹ • ((F (projected U A B C L Y s x) - s^2 • W) - F U)

@[simp] lemma residual_zero : residual F U A B C L Y W 0 x=0 := by simp [residual]

theorem lip {J:ℝ≥0} {M:Set Chart} (k:LipschitzOnWith J F M)
    (u:projected U A B C L Y s x∈M) (v:projected U A B C L Y s y∈M) :
    dist (residual F U A B C L Y W s x) (residual F U A B C L Y W s y) ≤
      ((J:ℝ)*|s|^6)*dist x y := by
  have g:=effect_lip k u v
  simp only [effect,dist_eq_norm,←smul_sub,norm_smul,sub_sub_sub_cancel_right] at g
  simp only [residual,dist_eq_norm,←smul_sub,norm_smul,sub_sub_sub_cancel_right]
  exact g

end VelocityTriangle

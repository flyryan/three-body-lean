module

public import ThreeBody.ScaleGravity

/-! # Scaling a complete fall, including its first singular endpoint -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

theorem scaled_drop (ha : 0 < a) (ht : 0 < T) (H : Drop M (factor a*T) q v) :
    Drop M T (unscale a q) (unscaleV a v) := by
  have hi := scale_interval (factor_pos ha) (T := factor a*T) (S := T) rfl
  exact ⟨ht,by simp [unscaleV,H.rest],
    fun _ hs => scale_rank ha (H.rank _ (hi hs)),
    fun _ hs => scale_speed ha (H.speed _ (hi hs)),
    fun _ hs => scale_force ha (H.newton _ (hi hs))⟩

theorem scaled_contact (ha : 0 < a) (ht : 0 < T) (H : Contact M (factor a*T) q v) :
    Contact M T (unscale a q) (unscaleV a v) := by
  have hi : MapsTo (fun s => factor a*s) (Ico 0 T) (Ico 0 (factor a*T)) :=
    fun _ hs => ⟨mul_nonneg (factor_pos ha).le hs.1,mul_lt_mul_of_pos_left hs.2 (factor_pos ha)⟩
  have hc := H.continuous.comp (continuous_const.mul continuous_id).continuousOn
    (scale_interval (factor_pos ha) (T := factor a*T) (S := T) rfl)
  exact ⟨ht,by simp [unscaleV,H.rest],hc.const_smul a⁻¹,
    fun _ hs => scale_rank ha (H.rank _ (hi hs)),
    fun _ hs => scale_speed ha (H.speed _ (hi hs)),
    fun _ hs => scale_force ha (H.newton _ (hi hs))⟩

theorem scaled_first (ha : 0 < a) (ht : 0 < T) (H : FirstContact M (factor a*T) q v) :
    FirstContact M T (unscale a q) (unscaleV a v) := by
  refine ⟨scaled_contact ha ht H.toContact,(line_iff _).mpr ?_⟩
  intro ht'
  apply (line_iff _).mp H.line
  have he := scale_rank (inv_pos.mpr ha) ht'
  simpa [unscale,smul_smul,ha.ne'] using he

lemma scaled_source (ha : 0 < a) (hb : M.binding (q 0) = 1) :
    M.binding (unscale a q 0) = a := by
  rw [unscale,mul_zero,scale_binding M _ ha,hb,mul_one]

lemma scaled_finish (ha : 0 < a) (hb : distances (q (factor a*T)) = a • s) :
    distances (unscale a q T) = s := by
  rw [unscale,lengths_scale _ (inv_pos.mpr ha),hb,inv_smul_smul₀ ha.ne']

end Slice

end ThreeBody.Release

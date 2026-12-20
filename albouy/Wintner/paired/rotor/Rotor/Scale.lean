module

public import Rotor.Lift

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

variable [Fintype ι] {T : ℝ}

omit [Fintype ι] in
lemma size_scale (x : V ℝ) (l : ℝ) : len (l • x) = |l| * len x := by
  rw [len,len,root_real,root_real,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,Real.sqrt_mul (mul_self_nonneg _),←sq,Real.sqrt_sq_eq_abs]

lemma gravity (M : ι → ℝ) (x : Four.Row ι ℝ) (l : ℝ) :
    Four.force M (l • x) = (l/|l|) • ((1/|l|) • Four.force (fun i=>M i / |l|) x) := by
  funext i
  simp only [Four.force,Pi.smul_apply,←smul_sub,size_scale,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul,smul_smul,smul_smul,mul_inv_rev]
  congr 1
  simp only [div_eq_mul_inv]
  ring

lemma stretch (z : h≠0)
    (u : Four.Physical (fun i=>M i/|h|) (Ioi T) q v) :
    Four.Physical M (Ioi (T*|h|)) (fun t=>h • q (t/|h|)) (fun t=>(h/|h|) • v (t/|h|)) := by
  have h₀:=abs_pos.mpr z
  have f (t : ℝ) (i : t ∈ Ioi (T*|h|)) : t/|h| ∈ Ioi T := (lt_div_iff₀ h₀).mpr i
  refine ⟨fun i=>by simpa using (lt_div_iff₀ h₀).mp (u.mass i),isOpen_Ioi,isPreconnected_Ioi,?_,?_,?_⟩
  · intro t p i j g
    exact fun w=>u.apart _ (f t p) i j g ((smul_right_injective _ z) w)
  · intro t p
    have a:=((u.first _ (f t p)).scomp t ((hasDerivAt_id' t).div_const |h|)).const_smul h
    rw [smul_smul,←mul_div_assoc,mul_one] at a
    exact a
  · intro t p
    rw [gravity]
    exact ((u.second _ (f t p)).scomp t ((hasDerivAt_id' t).div_const |h|)).const_smul (h/|h|)

lemma scaled_future (z : h≠0) (u : Future (fun i=>M i/|h|) T q v r) :
    Future M (T*|h|) (fun t=>h • q (t/|h|)) (fun t=>(h/|h|) • v (t/|h|)) ((h/|h|) • r) := by
  have h₀:=abs_pos.mpr z
  have k : Tendsto (fun t:ℝ=>t/|h|) atTop atTop:=tendsto_id.atTop_div_const h₀
  refine ⟨mul_pos u.positive h₀,stretch z u.physical,?_,?_,?_,(u.velocity.comp k).const_smul _⟩
  · intro t i
    obtain ⟨n,w,a⟩:=u.planar (t/|h|) ((lt_div_iff₀ h₀).mpr i)
    exact ⟨n,w,fun i j=>by rw [Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,a,smul_zero]⟩
  · rintro ⟨n,w,c⟩
    apply u.changes
    refine ⟨n,w,?_⟩
    intro t i a b
    have v:=c (t*|h|) (mul_lt_mul_of_pos_right i h₀) a b
    dsimp only at v
    rw [mul_div_cancel_right₀ _ h₀.ne',Pi.smul_apply,Pi.smul_apply,←smul_sub,smul_dotProduct,
      smul_eq_mul] at v
    exact (mul_eq_zero.mp v).resolve_left z
  · apply ((u.linear.comp k).const_smul _).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
    simp only [Function.comp_apply,smul_smul]
    congr 1
    field_simp

end Rotor

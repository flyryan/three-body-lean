module

public import Tern.Convergence

@[expose] public section
noncomputable section
namespace Tern
open Set Filter Topology Four Tilt Harbor Ferry Dune Moor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j k l r : ι} {t h s C D : ℝ} {b:Bool} {π:Equiv.Perm ι}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w : ℝ→V ℝ} {X Y Z A B W N : V ℝ}

/-- Choose the same origin on both configurations. -/
def partner (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (o:ι) (Q:Row ι ℝ) :=
  Four.image π Z b (Q o-move Z b (Q (π o))) Q

lemma partner_gap (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (o:ι) (Q:Row ι ℝ) (l r:ι):
    partner π Z b o Q r - partner π Z b o Q l=move Z b (Q (π r)-Q (π l)):=by
  rw [partner,Four.image,Four.image,add_sub_add_left_eq_sub,move_sub]

lemma partner_error (π:Equiv.Perm ι) (Z:V ℝ) (b:Bool) (o:ι) (Q:Row ι ℝ) (l:ι):
    Q l-partner π Z b o Q l=defect π Z b Q o l:=by
  rw [partner,Four.image,defect,move_sub]
  abel

variable [Fintype ι]

lemma scaled_partner (p:Exterior m I q v u) (e:Aligned π Z b q o i):
    Tendsto (fun s:ℝ=>(s^3)⁻¹ • partner π Z b o (q (s^3))) atTop (𝓝 u):=by
  have a:Tendsto (fun s:ℝ=>q (s^3)-partner π Z b o (q (s^3))) atTop (𝓝 0):=by
    apply tendsto_pi_nhds.mpr
    intro l
    simpa only [Pi.sub_apply,Pi.zero_apply,partner_error] using e.1 o l
  have w:=(p.limit.comp Skiff.clock).sub ((tendsto_inv_atTop_zero.comp Skiff.clock).smul a)
  rw [smul_zero,sub_zero] at w
  refine w.congr fun s=>?_
  simp only [Function.comp_apply,smul_sub,sub_sub_cancel]

/-- The outer field is smooth even at the limiting pair when the
internal cluster force is omitted. The constant need not be explicit. -/
lemma distant (p:Exterior m I q v u) (e:Aligned π Z b q o i) (l:ι):
    ∃ C:ℝ,0≤C ∧ ∀ᶠ s:ℝ in atTop,
      ‖remote m u l (q (s^3)) l-remote m u l (partner π Z b o (q (s^3))) l‖ ≤
        C*‖q (s^3)-partner π Z b o (q (s^3))‖/s^9:=by
  obtain ⟨K,S,k,r⟩ := (beyond_smooth m u l).exists_lipschitzOnWith
  have h:=p.limit.comp Skiff.clock
  have g:=scaled_partner p e
  refine ⟨K,K.property,?_⟩
  filter_upwards [(h.prodMk_nhds (tendsto_pi_nhds.mp h l)).eventually k,
    (g.prodMk_nhds (tendsto_pi_nhds.mp g l)).eventually k,
    eventually_gt_atTop (0:ℝ)] with s hx hy hs
  let Q:=q (s^3)
  let R:=partner π Z b o Q
  have a:=r.dist_le_mul _ hx _ hy
  change dist (remote m u l ((s^3)⁻¹ • Q) l) (remote m u l ((s^3)⁻¹ • R) l) ≤
    K * dist ((s^3)⁻¹ • Q,((s^3)⁻¹ • Q) l) ((s^3)⁻¹ • R,((s^3)⁻¹ • R) l) at a
  have z:0<s^3:=by positivity
  have j:dist (((s^3)⁻¹ • Q) l) (((s^3)⁻¹ • R) l) ≤
      dist ((s^3)⁻¹ • Q) ((s^3)⁻¹ • R):=by
    rw [dist_eq_norm,dist_eq_norm]
    exact norm_le_pi_norm ((s^3)⁻¹ • Q-(s^3)⁻¹ • R) l
  rw [remote_scale _ _ _ _ _ z,remote_scale _ _ _ _ _ z,Prod.dist_eq,max_eq_left j,
    dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (sq_pos_of_pos z),
    dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr z)] at a
  change ‖remote m u l Q l-remote m u l R l‖ ≤ (K:ℝ)*‖Q-R‖/s^9
  field_simp at a ⊢
  exact a

end Tern

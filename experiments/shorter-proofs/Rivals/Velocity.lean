/-! ## Moving along an affine line of velocities

If the direction leaves the three radial rates unchanged and has nonzero
relative velocities on every edge, the large parameters give complete
motions. For a collinear release one transverse vector suffices.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Sides.Scatter
open Turn (rates Feasible Rates)

variable {M : Masses} {P V W R : Triple3} {X U Z : E} {d : ℝ} {r : Rates}

lemma far (U : E) (hz : Z ≠ 0) : Tendsto (fun s : ℝ => ‖U+s • Z‖) atTop atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hp := norm_pos_iff.mpr hz
  filter_upwards [eventually_ge_atTop ((B+‖U‖)/‖Z‖)] with s hs
  have ha := (div_le_iff₀ hp).mp hs
  have h := norm_sub_norm_le (s • Z) (-U)
  rw [norm_neg,sub_neg_eq_add,add_comm (s • Z),norm_smul,Real.norm_eq_abs] at h
  linarith only [ha,h,mul_le_mul_of_nonneg_right (le_abs_self s) hp.le]

lemma fast (M : Masses) (U : E) (hx : 2*d < ‖X‖) (hz : Z ≠ 0) (ht : ⟪X,Z⟫ = 0) :
    ∀ᶠ s : ℝ in atTop, Fast M d X (U+s • Z) := by
  filter_upwards [(far U hz).eventually
    (eventually_ge_atTop (2*(d+2*cost M d)^2+(⟪X,U⟫/d)^2+1))] with s hs
  refine ⟨hx,?_⟩
  rw [inner_add_right,real_inner_smul_right,ht,mul_zero,add_zero]
  nlinarith only [hs,sq_nonneg (‖U+s • Z‖-1/2)]

lemma edges (V R : Triple3) (s : ℝ) :
    a (V+s • R) = a V+s • a R ∧ b (V+s • R) = b V+s • b R ∧
    c (V+s • R) = c V+s • c R := by
  simp only [a,b,c,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
  exact ⟨by module,by module,by module⟩

lemma same_rates (V : Triple3) (h : rates P R = 0) (s : ℝ) :
    rates P (V+s • R) = rates P V := by
  obtain ⟨x,y,z⟩ := edges V R s
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  simp only [rates,x,y,z,inner_add_right,real_inner_smul_right,h.1,h.2.1,h.2.2,mul_zero,add_zero]

lemma growing (M : Masses) (V : Triple3) (hd : 0 < d) (hp : 2*d < gap P)
    (hr : Sundman.ordinary R) (h : rates P R = 0) :
    ∀ᶠ s : ℝ in atTop, Swift M d P (V+s • R) := by
  simp only [gap,lt_min_iff] at hp
  rw [ordinary_edges] at hr
  simp only [rates,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero] at h
  filter_upwards [fast M (a V) hp.1 hr.1 h.1,fast M (b V) hp.2.1 hr.2.1 h.2.1,
    fast M (c V) hp.2.2 hr.2.2 h.2.2] with s x y z
  obtain ⟨e,f,g⟩ := edges V R s
  exact ⟨hd,e.symm ▸ x,f.symm ▸ y,g.symm ▸ z⟩

lemma flat (M : Masses) (hd : 0 < d) (hp : 2*d < gap P) (hc : Collinear P)
    (hr : Feasible P r) :
    ∃ V W, Swift M d P V ∧ Swift M d P W ∧ rates P V = r ∧ rates P W = r ∧
      rows P V ≠ rows P W := by
  have ho := (positive P).mp (by linarith only [hd,hp])
  obtain ⟨V,_,hv,_⟩ := Turn.along_line ho hc hr
  obtain ⟨z,hz,k⟩ := Turn.off_axis ho
  have hn := real_inner_self_pos.mp k
  let R := Turn.pack z z
  have h : rates P R = 0 := by
    obtain ⟨t,ht⟩ := hc
    simp only [R,rates,Turn.first,Turn.second,Congruence.last,ht,
      inner_neg_left,inner_neg_right,inner_add_left,inner_add_right,real_inner_smul_left,
      hz,mul_zero,add_zero,neg_zero]
    rfl
  have r₀ : Sundman.ordinary R := by
    rw [ordinary_edges]
    change a R ≠ 0 ∧ b R ≠ 0 ∧ c R ≠ 0
    simp only [R,Turn.first,Turn.second,Turn.third,neg_ne_zero,← two_smul ℝ]
    exact ⟨hn,hn,smul_ne_zero (by norm_num) hn⟩
  have good := growing M V hd hp r₀ h
  obtain ⟨s,hs⟩ := good.exists
  obtain ⟨t,ht,lt⟩ := (good.and ((far (a V) hn).eventually
    (eventually_gt_atTop ‖a (V+s • R)‖))).exists
  refine ⟨_,_,hs,ht,(same_rates V h s).trans hv,(same_rates V h t).trans hv,?_⟩
  intro eq
  have he := congrArg (fun a => a.1.2.2) eq
  change ⟪a (V+s • R),a (V+s • R)⟫ = ⟪a (V+t • R),a (V+t • R)⟫ at he
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,(edges V R t).1] at he
  exact (pow_lt_pow_left₀ lt (norm_nonneg _) (by decide : 2 ≠ 0)).ne
    (by simpa only [R,Turn.first] using he)

end ThreeBody.Space.Sides.Scatter
end
end

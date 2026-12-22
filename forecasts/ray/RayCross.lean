module

public import RayGrid

/-! A crossing in each cell of the rescaled grid. -/
@[expose] public noncomputable section
namespace Drive.Ray
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release Ephem
open Seven (masses)
variable {f : ℝ → Triple3} {ν t ε a b : ℝ} {i : ℕ}

lemma Model.locate (m : Model f ν) (h : t ∈ Icc (fence ν i) (fence ν (i+1)))
    (hz : signal f (signAt i) t = 0) :
    |ν*(t-72)-(target i+0.8060134)| ≤ 0.016 ∧
      signAt i*C f t ∈ Icc (-0.9906) (-0.9868) := by
  obtain ⟨k,l⟩ := m.cell h
  obtain ⟨d,g,q⟩ := m.compare k (tags m.inputs i)
  have e := (mul_eq_zero.mp hz).resolve_left (show signAt i ≠ 0 from
    pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
  rw [e] at g q
  obtain ⟨x,y⟩ := g.center l
  refine ⟨?_,y⟩
  have z := abs_le.mp g.vertical
  have w : |sin d| ≤ 0.0019 := abs_le.mpr (by constructor <;> linarith only [z.1,z.2])
  have r : |d| ≤ 0.183 := abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,
      (abs_le.mp q).1,(abs_le.mp q).2])
  have o := abs_sub_sin_le d
  have p := pow_le_pow_left₀ (abs_nonneg d) r 3
  have v : |d| ≤ 0.006 := by
    linarith only [w,o,p,show |d| ≤ |d-sin d|+|sin d| by
      simpa using abs_add_le (d-sin d) (sin d)]
  rw [delay,scaled] at q
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2,
    (abs_le.mp q).1,(abs_le.mp q).2])

lemma Model.bounds (m : Model f ν) (ht : 72 ≤ t) :
    3 ≤ angularRate masses f t ∧ |perturb driftQ masses f t| ≤ 0.001 := by
  have a := m.arc t ht
  have r := m.rates ht
  constructor
  · have w : 4 ≤ energyRoot masses f t := le_of_sq_le_sq
      ((show (4:ℝ)^2 ≤ 16.289425 by norm_num).trans r.size.1) (state a).positive.le
    rw [angularRate,Scattering.omega,le_div_iff₀ (state a).pos]
    change 3*‖innerPos f t‖ ≤ energyRoot masses f t
    linarith only [w,show ‖innerPos f t‖ ≤ 9/8 from a.inside.2.le]
  apply (driftQ_bound a (r.root t (right_mem_Icc.mpr ht))).trans
  apply le_trans (div_le_div_of_nonneg_left (feeS_pos _ (by norm_num)).le
    (by norm_num) (pow_le_pow_left₀ (by norm_num) (m.launch.gap.trans (gap_monotone a)) 3))
  rw [feeS,constants.1,gm_first]
  norm_num [outgoing,masses]

lemma Model.crossing (m : Model f ν) (i : ℕ) :
    ∃ t, Drive.Passage (signal f (signAt i)) (fence ν i) (fence ν (i+1)) t := by
  have h := m.ordered (Nat.lt_succ_self i)
  have g := tags m.inputs i
  obtain ⟨_,l,_⟩ := m.compare (m.cell (i:=i) (left_mem_Icc.mpr h.le)).1 g
  obtain ⟨_,r,_⟩ := m.compare (m.cell (i:=i) (right_mem_Icc.mpr h.le)).1 g
  rw [m.inverse] at l
  rw [m.inverse,delay_right] at r
  apply Drive.cross (g:=signal f (signAt i)) _ _ (l.startBound (delay_left _))
    (r.endBound ⟨le_rfl,by linarith only [pi_lt_d20]⟩) h
  · intro t ht
    exact ((components (m.arc t (m.cell ht).1)).1.const_mul _).continuousAt.continuousWithinAt
  intro t ht hz
  have k := (m.cell ht).1
  obtain ⟨u,v⟩ := m.bounds k
  have y := mul_le_mul_of_nonneg_left (m.locate ht hz).2.2
    (le_trans (by norm_num : (0:ℝ) ≤ 3) u)
  have z : signAt i * perturb driftQ masses f t ≤ 0.001 := by
    rcases g.sign with e|e <;> rw [e] <;> linarith only [(abs_le.mp v).1,(abs_le.mp v).2]
  refine ⟨_,?_,(components (m.arc t k)).1.const_mul (signAt i)⟩
  change signAt i*(angularRate masses f t*C f t+perturb driftQ masses f t) < 0
  linarith only [y,u,z]

lemma Model.velocity (m : Model f ν) (ht : 72 ≤ t) :
    ∃ b > 0, HasDerivAt (rangeAt f) (b*S f t) t := by
  have a := m.arc t ht
  have k := gm_pos masses
  have w : 0 < energyRoot masses f t := (state a).positive
  have z : 0 < rangeAt f t := (state a).pos
  refine ⟨gm masses/(rangeAt f t*energyRoot masses f t),by positivity,?_⟩
  have d : HasDerivAt (rangeAt f) (⟪innerPos f t,innerVel f t⟫/rangeAt f t) t :=
    radial_rate z (motion a).1
  apply d.congr_deriv
  rw [show S f t = energyRoot masses f t*⟪innerPos f t,innerVel f t⟫/gm masses by rfl]
  field_simp

lemma Model.turn (m : Model f ν)
    (w : Drive.Passage (signal f (signAt i)) (fence ν i) (fence ν (i+1)) t) :
    Turn (rangeAt f) (signAt i) (fence ν i) (fence ν (i+1)) t := by
  have d (s) (hs : s ∈ Icc (fence ν i) (fence ν (i+1))) :
      HasDerivAt (fun x => signAt i*rangeAt f x) (signAt i*deriv (rangeAt f) s) s ∧
      ∃ b > 0, signAt i*deriv (rangeAt f) s = b*signal f (signAt i) s := by
    obtain ⟨b,hb,e⟩ := m.velocity (m.cell hs).1
    rw [e.deriv]
    exact ⟨e.const_mul _,b,hb,mul_left_comm _ _ _⟩
  have z := w.interior
  have j := Icc_subset_Icc_right (b:=fence ν i) z.2.le
  have k := Icc_subset_Icc_left (b:=fence ν (i+1)) z.1.le
  have pos (s) (hs : s ∈ Ico (fence ν i) t) : 0 < signAt i*deriv (rangeAt f) s := by
    obtain ⟨_,hb,e⟩ := (d s (j (Ico_subset_Icc_self hs))).2
    rw [e]; exact mul_pos hb (w.before s hs)
  have neg (s) (hs : s ∈ Ioc t (fence ν (i+1))) : signAt i*deriv (rangeAt f) s < 0 := by
    obtain ⟨_,hb,e⟩ := (d s (k (Ioc_subset_Icc_self hs))).2
    rw [e]; exact mul_neg_of_pos_of_neg hb (w.after s hs)
  refine ⟨z,?_,pos,neg,?_,?_⟩
  · obtain ⟨_,_,e⟩ := (d t (Ioo_subset_Icc_self z)).2
    rw [w.zero,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (by norm_num : (-1:ℝ) ≠ 0))
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s hs =>
      (d s (j hs)).1.continuousAt.continuousWithinAt)
    intro s hs
    rw [interior_Icc] at hs
    rw [(d s (j (Ioo_subset_Icc_self hs))).1.deriv]
    exact pos s (Ioo_subset_Ico_self hs)
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun s hs =>
    (d s (k hs)).1.continuousAt.continuousWithinAt)
  intro s hs
  rw [interior_Icc] at hs
  rw [(d s (k (Ioo_subset_Icc_self hs))).1.deriv]
  exact neg s (Ioo_subset_Ioc_self hs)

end Drive.Ray

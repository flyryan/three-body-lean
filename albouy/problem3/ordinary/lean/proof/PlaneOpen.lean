import PlaneKinetic

/-! A nonempty open set of seven starting parameters for each prescribed energy. -/
namespace Three.RealPhase.Data.Plane
noncomputable section
open Filter Topology
abbrev Params := Fin 7 → ℝ
def x (z : Params) : V ℝ := ![z 0,z 1,z 2]
def y (z : Params) : V ℝ := ![z 3,z 4,z 2*z 4/z 1]
def p (z : Params) : V ℝ := ![z 5,z 6,z 2*z 6/z 1]
def q (z : Params) : V ℝ := ![(z 0*z 6-z 1*z 5)/z 4,0,0]

structure Accept (m : Data) (h : ℝ) (z : Params) : Prop where
  x1 : 0<z 1
  y1 : 0<z 4
  area : z 0*z 4-z 1*z 3≠0
  room : m.cost (p z) (q z)<h+m.G*m.m₁*m.m₂/len (x z)

variable {m : Data} {h : ℝ} {z : Params}
lemma Accept.nx (a : Accept m h z) : x z≠0 :=
  fun e => a.x1.ne' (congrFun e 1)
lemma Accept.ny (a : Accept m h z) : y z≠0 :=
  fun e => a.y1.ne' (congrFun e 1)
lemma Accept.nz (a : Accept m h z) : x z+y z≠0 :=
  fun e => (add_pos a.x1 a.y1).ne' (congrFun e 1)

lemma Accept.open_at (a : Accept m h z) : ∀ᶠ w in 𝓝 z, Accept m h w := by
  have xa := a.x1.ne'
  have ya := a.y1.ne'
  have co (i : Fin 7) : ContinuousAt (fun w : Params => w i) z :=
    (continuous_apply _).continuousAt
  have k : ContinuousAt (fun w : Params => m.cost (p w) (q w)) z := by
    simp [cost_form,dot3,p,q]
    have p2 : ContinuousAt (fun w => w 2*w 6/w 1) z :=
      ((co 2).mul (co 6)).div (co 1) xa
    have q0 : ContinuousAt (fun w => (w 0*w 6-w 1*w 5)/w 4) z :=
      (((co 0).mul (co 6)).sub ((co 1).mul (co 5))).div (co 4) ya
    have v := (((co 5).mul (co 5)).add ((co 6).mul (co 6))).add (p2.mul p2)
    exact (((continuousAt_const.mul v).sub (continuousAt_const.mul ((co 5).mul q0))).add
      (continuousAt_const.mul (q0.mul q0))).div continuousAt_const (by norm_num)
  have u : ContinuousAt (fun w : Params => h+m.G*m.m₁*m.m₂/len (x w)) z := by
    apply ContinuousAt.add continuousAt_const
    apply ContinuousAt.div continuousAt_const
    · apply ContinuousAt.sqrt
      simp [x,dot3]
      fun_prop
    · exact (length_pos_iff _).mpr a.nx
  have l : ContinuousAt (fun w : Params => w 0*w 4-w 1*w 3) z := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt (co 1) a.x1,
    continuousAt_const.eventually_lt (co 4) a.y1,l.eventually_ne a.area,
    k.eventually_lt u a.room] with w b c d e
  exact ⟨b,c,d,e⟩

theorem feasible (m : Data) (h : ℝ) : ∃ z, Accept m h z := by
  let t := 1+|h|
  have ht : 0<t := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hg := mul_pos (mul_pos m.hG m.h₁) m.h₂
  let s := m.G*m.m₁*m.m₂/t
  have hs : 0<s := div_pos hg ht
  let v : Params := ![0,s,0,1,1,0,0]
  have xlen : len (x v)=s := by simp [v,x,len,dot3,Real.sqrt_mul_self hs.le]
  have k : m.cost (p v) (q v)=0 := by simp [m.cost_form,v,p,q,dot3]
  refine ⟨v,hs,one_pos,?_,?_⟩
  · simp [v,hs.ne']
  rw [k,xlen,show m.G*m.m₁*m.m₂/s=t by
    apply (div_eq_iff hs.ne').mpr
    exact ((div_eq_iff ht.ne').mp (rfl : m.G*m.m₁*m.m₂/t=s)).trans (mul_comm s t)]
  unfold t
  linarith [neg_le_abs h]

open MvPolynomial
theorem independent (m : Data) (h : ℝ) (f : MvPolynomial (Fin 7) ℝ)
    (k : ∀ z, Accept m h z → eval z f=0) : f=0 := by
  obtain ⟨z,a⟩ := feasible m h
  obtain ⟨ε,b,r⟩ := Metric.mem_nhds_iff.mp a.open_at
  apply MvPolynomial.funext_set (fun i => Set.Ioo (z i-ε) (z i+ε))
    (fun i => Set.Ioo_infinite (by linarith))
  intro v hv
  rw [map_zero]
  apply k v
  apply r
  rw [Metric.mem_ball,dist_pi_lt_iff b]
  intro i
  obtain ⟨l,u⟩ := hv i (Set.mem_univ _)
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

#print axioms independent
end
end Three.RealPhase.Data.Plane

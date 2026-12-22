import LevelMotion

/-! Every real energy and angular momentum are attained simultaneously.
Use a small collinear pair for the potential well and split the two
momenta into orthogonal radial and transverse parts. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

lemma perpendicular (ℓ : V ℝ) : ∃ d : V ℝ, d≠0 ∧ d ⋆₃ ℓ=0 := by
  by_cases h : ℓ 0=0
  · refine ⟨unit 0,?_,by rwa [unit_dot]⟩
    intro e
    have k := congrFun e 0
    simp [unit] at k
  · refine ⟨![-ℓ 1,ℓ 0,0],?_,by simp [dot3];ring⟩
    intro e
    exact h (congrFun e 1)

lemma transverse_momentum (ℓ : V ℝ) :
    ∃ d b : V ℝ, d≠0 ∧ d ⋆₃ b=0 ∧ d ×₃ b=ℓ := by
  obtain ⟨d,n,k⟩ := perpendicular ℓ
  refine ⟨d,(d ⋆₃ d)⁻¹ • (ℓ ×₃ d),n,?_,?_⟩
  · rw [dot_mul,orthogonal,mul_zero]
  · rw [cross_scaled,double_cross,k,zero_smul,sub_zero,smul_smul,
      inv_mul_cancel₀ (norm_positive n).ne',one_smul]

variable (m : Data)

def launchV (a b : V ℝ) : Triple :=
  ⟨(-m.m₁⁻¹) • a, m.m₂⁻¹ • (a-b), m.m₃⁻¹ • b⟩

lemma launch_center (a b : V ℝ) : m.Centered (m.launchV a b) := by
  rw [Centered,launchV]
  simp only [smul_smul,mul_neg,mul_inv_cancel₀ m.h₁.ne',mul_inv_cancel₀ m.h₂.ne',
    mul_inv_cancel₀ m.h₃.ne',neg_one_smul,one_smul]
  abel

lemma launch_angle (p : Triple) (a b : V ℝ) :
    m.angular p (m.launchV a b)=(p.b-p.a) ×₃ a+(p.c-p.b) ×₃ b := by
  rw [angular,launchV]
  simp only [cross_scaled,smul_smul,mul_neg,mul_inv_cancel₀ m.h₁.ne',
    mul_inv_cancel₀ m.h₂.ne',mul_inv_cancel₀ m.h₃.ne',neg_one_smul,one_smul,cross_diff]
  funext j
  simp only [cross,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
  fin_cases j <;> simp <;> ring

def radialCost (d : V ℝ) := (m.m₁⁻¹+m.m₂⁻¹)*(d ⋆₃ d)/2
def spinCost (b : V ℝ) := (m.m₂⁻¹+m.m₃⁻¹)*(b ⋆₃ b)/2

lemma launch_kinetic (d b : V ℝ) (db : d ⋆₃ b=0) (t : ℝ) :
    m.kinetic (m.launchV (t • d) b)=m.radialCost d*t^2 + m.spinCost b := by
  have i := m.h₁.ne'
  have j := m.h₂.ne'
  have k := m.h₃.ne'
  simp only [kinetic,launchV,radialCost,spinCost,mul_dot,dot_mul,sub_dot,dot_sub,
    db,dot_comm b d]
  field_simp
  ring

lemma length_scaled {t : ℝ} (ht : 0<t) (d : V ℝ) : len (t • d)=t*len d := by
  rw [len,mul_dot,dot_mul,←mul_assoc,Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self ht.le]
  rfl

lemma deep_pair {d : V ℝ} (n : d≠0) (u : ℝ) :
    ∃ (p : Triple) (s : ℝ), m.Centered p ∧ p.apart ∧ p.b-p.a=s • d ∧ p.c-p.b=d ∧
      u<m.potential p := by
  let t := 1+|u|
  have higher : u<t := lt_of_le_of_lt (le_abs_self _) (lt_add_of_pos_left _ zero_lt_one)
  have ht : 0<t := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have hd : 0<len d := Real.sqrt_pos.mpr (norm_positive n)
  have hg := mul_pos (mul_pos m.hG m.h₁) m.h₂
  let s := m.G*m.m₁*m.m₂/(t*len d)
  have hs : 0<s := div_pos hg (mul_pos ht hd)
  let q : Point := pack (s • d) d
  let p := m.body q
  have x : p.b-p.a=s • d := by
    rw [←p.ex,m.body_pair];exact funext fun _ => at_x q _
  have y : p.c-p.b=d := by
    rw [←p.ey,m.body_pair];exact funext fun _ => at_y q _
  have z : p.c-p.a=(s+1) • d := by
    rw [add_smul,one_smul,←x,←y];abel
  have hz := add_pos hs zero_lt_one
  refine ⟨p,s,m.body_centered _,⟨?_,?_,?_⟩,x,y,?_⟩
  · exact (sub_ne_zero.mp (x ▸ smul_ne_zero hs.ne' n : p.b-p.a≠0)).symm
  · exact (sub_ne_zero.mp (y ▸ n : p.c-p.b≠0)).symm
  · exact (sub_ne_zero.mp (z ▸ smul_ne_zero hz.ne' n : p.c-p.a≠0)).symm
  rw [potential,x,y,z,length_scaled hs,length_scaled hz]
  have eq : m.G*m.m₁*m.m₂/(s*len d)=t := by
    apply (div_eq_iff (mul_pos hs hd).ne').mpr
    exact (div_eq_iff (mul_pos ht hd).ne' |>.mp (rfl : m.G*m.m₁*m.m₂/(t*len d)=s)).trans
      (by ring)
  rw [eq]
  exact higher.trans ((lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₂) m.h₃) hd)).trans
    (lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₃) (mul_pos hz hd))))

theorem realize_joint (h : ℝ) (ℓ : V ℝ) :
    ∃ r : Snapshot, m.Valid r ∧ m.energy r.1 r.2=h ∧ m.angular r.1 r.2=ℓ := by
  obtain ⟨d,b,n,q,k⟩ := transverse_momentum ℓ
  obtain ⟨p,s,c,u,x,y,deep⟩ := m.deep_pair n (m.spinCost b-h)
  have rd : 0<m.radialCost d := div_pos
    (mul_pos (add_pos (inv_pos.mpr m.h₁) (inv_pos.mpr m.h₂)) (norm_positive n)) zero_lt_two
  have w : 0<h+m.potential p-m.spinCost b := by linarith
  let t := Real.sqrt ((h+m.potential p-m.spinCost b)/m.radialCost d)
  refine ⟨(p,m.launchV (t • d) b),⟨u,c,m.launch_center _ _⟩,?_,?_⟩
  · change m.energy p (m.launchV (t • d) b)=h
    rw [energy,m.launch_kinetic _ _ q,show t^2=_ from Real.sq_sqrt (div_pos w rd).le,
      mul_div_cancel₀ _ rd.ne']
    ring
  · change m.angular p (m.launchV (t • d) b)=_
    rw [m.launch_angle,x,y,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero,zero_add,k]

#print axioms realize_joint
end
end Three.RealPhase.Data

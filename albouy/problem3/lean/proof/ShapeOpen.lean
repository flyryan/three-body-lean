import SideCompression

/-! Every plane spanned by a noncollinear pair admits all triangles
whose three side lengths lie in the open interval (1,2). -/
namespace Three.RealPhase.Data.Restriction
noncomputable section

lemma normalize {x : V ℝ} (k : x≠0) :
    ((len x)⁻¹ • x) ⋆₃ ((len x)⁻¹ • x)=1 := by
  have n := (length_pos_iff x).mpr k
  have w : x ⋆₃ x=len x*len x := (Real.mul_self_sqrt (sq_nonneg x)).symm
  rw [mul_dot,dot_mul,w]
  field_simp

lemma orthobasis {x y : V ℝ} (n : x ×₃ y≠0) :
    ∃ (e f : V ℝ) (p q r : ℝ), e=p • x ∧ f=q • x+r • y ∧
       e ⋆₃ e=1 ∧ f ⋆₃ f=1 ∧ e ⋆₃ f=0 := by
  have k : x≠0 := by intro b;exact n (by rw [b,zero_cross])
  let t := (x ⋆₃ y)/(x ⋆₃ x)
  let z := y-t • x
  have u : z≠0 := by
    intro h
    apply n
    rw [sub_eq_zero.mp h,cross_scaled,cross_self,smul_zero]
  have a : x ⋆₃ z=0 := by
    rw [show z=y-t • x from rfl,dot_sub,dot_mul,
      show t*(x ⋆₃ x)=x ⋆₃ y from div_mul_cancel₀ _ (norm_positive k).ne',sub_self]
  refine ⟨(len x)⁻¹ • x,(len z)⁻¹ • z,(len x)⁻¹,-((len z)⁻¹*t),(len z)⁻¹,rfl,?_,
    normalize k,normalize u,?_⟩
  · rw [neg_smul,←smul_smul,show z=y-t • x from rfl,smul_sub];abel
  rw [mul_dot,dot_mul,a,mul_zero,mul_zero]

theorem lengths {x y : V ℝ} (n : x ×₃ y≠0) {s : Edge → ℝ}
    (t : ∀ e, s e∈Set.Ioo (1:ℝ) 2) :
    ∃ a b c d : ℝ, dist (pack (a • x + b • y) (c • x + d • y))=s := by
  obtain ⟨e,f,p,q,r,pe,qf,ex,fy,ef⟩ := orthobasis n
  let a := s .x
  let b := s .y
  let c := s .z
  obtain ⟨ax,bx⟩ : 1<a ∧ a<2 := t .x
  obtain ⟨ay,by'⟩ : 1<b ∧ b<2 := t .y
  obtain ⟨az,bz⟩ : 1<c ∧ c<2 := t .z
  have na : 0<a := by linarith
  have nb : 0<b := by linarith
  have nc : 0<c := by linarith
  let d := (c^2-a^2-b^2)/(2*a)
  have eq : d*(2*a)=c^2-a^2-b^2 := div_mul_cancel₀ _ (mul_pos zero_lt_two na).ne'
  have lq : -b<d := by
    apply lt_of_mul_lt_mul_right _ (mul_pos zero_lt_two na).le
    rw [eq]
    linarith only [mul_pos (show 0<c-a+b by linarith) (show 0<c+a-b by linarith)]
  have lr : d<b := by
    apply lt_of_mul_lt_mul_right _ (mul_pos zero_lt_two na).le
    rw [eq]
    linarith only [mul_pos (show 0<a+b-c by linarith) (show 0<a+b+c by linarith)]
  have w : 0≤b^2-d^2 := by linarith only [mul_pos (sub_pos.mpr lr) (show 0<b+d by linarith)]
  let u := Real.sqrt (b^2-d^2)
  have hu : u^2=b^2-d^2 := Real.sq_sqrt w
  let l := a • e
  let v := d • e + u • f
  have xx : l ⋆₃ l=a^2 := by unfold l;rw [mul_dot,dot_mul,ex];ring
  have yy : v ⋆₃ v=b^2 := by
    unfold v
    simp only [add_dot,dot_add,mul_dot,dot_mul,ex,fy,ef,dot_comm f e]
    linear_combination hu
  have xy : l ⋆₃ v=a*d := by
    unfold l v
    rw [mul_dot,dot_add,dot_mul,dot_mul,ex,ef]
    ring
  have zz : (l+v) ⋆₃ (l+v)=c^2 := by
    rw [add_dot,dot_add l l v,dot_add v l v,xx,yy,xy,dot_comm v l,xy]
    linear_combination eq
  refine ⟨a*p,0,d*p+u*q,u*r,?_⟩
  rw [show (a*p) • x + (0:ℝ) • y=l by unfold l;rw [pe,smul_smul,zero_smul,add_zero],
     show (d*p+u*q) • x + (u*r) • y=v by
       unfold v;rw [pe,qf,smul_add,smul_smul,smul_smul,smul_smul,add_smul,add_assoc]]
  have xp : edgeAt (pack l v) .x=l := funext fun i => at_x _ i
  have yp : edgeAt (pack l v) .y=v := funext fun i => at_y _ i
  funext i
  rw [dist]
  cases i with
  | x => rw [xp,xx,Real.sqrt_sq na.le]
  | y => rw [yp,yy,Real.sqrt_sq nb.le]
  | z => rw [at_z,xp,yp,zz,Real.sqrt_sq nc.le]

#print axioms lengths
end
end Three.RealPhase.Data.Restriction

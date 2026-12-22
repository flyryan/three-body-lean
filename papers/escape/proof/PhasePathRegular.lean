import PhaseRootsFinal

/-! Univariate rational functions regular at both ends of an interpolation. Poles between them are allowed. -/
namespace Three.PhasePath
noncomputable section
open Filter Topology Polynomial
variable {f g w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ} {s v : ℝ}

def Regular (f : ℝ→ℝ) : Prop :=
  ∃ p q : ℝ[X], q.eval 0≠0 ∧ q.eval 1≠0 ∧ ∀ s:ℝ, q.eval s≠0 → f s=p.eval s/q.eval s

lemma Regular.const (c : ℝ) : Regular (fun _=>c) := by
  exact ⟨C c,1,by simp⟩

lemma Regular.id : Regular (fun t=>t) :=
  ⟨X,1,by simp⟩

lemma Regular.add (a : Regular f) (b : Regular g) : Regular (fun t=>f t+g t) := by
  obtain ⟨p,q,n,x,h⟩:=a
  obtain ⟨y,z,j,k,r⟩:=b
  refine ⟨p*z+q*y,q*z,by simpa using mul_ne_zero n j,by simpa using mul_ne_zero x k,?_⟩
  intro t u
  rw [eval_mul] at u
  obtain ⟨d,e⟩:=mul_ne_zero_iff.mp u
  dsimp only
  rw [h t d,r t e,eval_add,eval_mul,eval_mul,eval_mul,div_add_div _ _ d e]

lemma Regular.mul (a : Regular f) (b : Regular g) : Regular (fun t=>f t*g t) := by
  obtain ⟨p,q,n,x,h⟩:=a
  obtain ⟨y,z,j,k,r⟩:=b
  refine ⟨p*y,q*z,by simpa using mul_ne_zero n j,by simpa using mul_ne_zero x k,?_⟩
  intro t u
  rw [eval_mul] at u
  obtain ⟨d,e⟩:=mul_ne_zero_iff.mp u
  dsimp only
  rw [h t d,r t e,eval_mul,eval_mul,div_mul_div_comm]

lemma Regular.sub (a : Regular f) (b : Regular g) : Regular (fun t=>f t-g t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((Regular.const (-1)).mul b)

lemma Regular.sq (a : Regular f) : Regular (fun t=>f t^2) := by
  simpa only [pow_two] using a.mul a

lemma Regular.inv (a : Regular f) (m : f 0≠0) (l : f 1≠0) : Regular (fun t=>(f t)⁻¹) := by
  obtain ⟨p,q,n,x,h⟩:=a
  have j:p.eval 0≠0:=fun k=>m (by rw [h 0 n,k,zero_div])
  have k:p.eval 1≠0:=fun k=>l (by rw [h 1 x,k,zero_div])
  refine ⟨q*q,p*q,by simpa using mul_ne_zero j n,by simpa using mul_ne_zero k x,?_⟩
  intro t u
  rw [eval_mul] at u
  have d:=(mul_ne_zero_iff.mp u).2
  dsimp only
  rw [h t d,inv_div,eval_mul,eval_mul,mul_div_mul_right _ _ d]

lemma Regular.div (a : Regular f) (b : Regular g) (m : g 0≠0) (l : g 1≠0) :
    Regular (fun t=>f t/g t) := by
  simpa only [div_eq_mul_inv] using a.mul (b.inv m l)

end
end Three.PhasePath

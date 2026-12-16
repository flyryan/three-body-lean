module

public import ThreeBody.SpaceSturmIndex

/-! # Multiplicity-independent sign contributions at all real roots. -/
@[expose] public section
noncomputable section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

variable {x : ℝ} {p q : ℝ[X]}

lemma simple_term (w : ℝ[X]) (hp : eval x p≠0) (hq : eval x q≠0)
    (hs : 0<eval x p*eval x q) :
    localIndex x ((X-C x)*p) (q*w) = 2*(sign (w.eval x) : ℤ) := by
  by_cases hw : eval x w=0
  · obtain ⟨s,rfl⟩ := (dvd_iff_isRoot.mpr hw : X-C x ∣ w)
    rw [mul_left_comm q, index_factor (X_sub_C_ne_zero x),index_coprime_at _ hp,hw]
    simp
  have he : eval x (q*w)≠0 := by rw [eval_mul]; exact mul_ne_zero hq hw
  have h₀ : eval x ((X-C x)*p)=0 := by simp
  have hj : eval x (p*(q*w))≠0 := by rw [eval_mul]; exact mul_ne_zero hp he
  rw [regular _ _ (Or.inr he),ite_eq_left h₀,mul_assoc,jump_factor _ _ hj,eval_mul,eval_mul,
    ←mul_assoc,sign_mul,sign_pos hs,one_mul]

/-- Repeated roots contribute once, with the sign of the probe. -/
lemma multiplicity (n : ℕ) (r w : ℝ[X]) (hr : eval x r≠0) :
    let f := (X-C x)^(n+1)*r
    localIndex x f (derivative f * w)=2*(sign (eval x w) : ℤ) := by
  intro f
  let y := X-C x
  let b := C (n.succ:ℝ)*r+y*derivative r
  have hl : eval x b=(n.succ:ℝ)*eval x r := by simp [b,y]
  have hd : derivative f=y^n*b := by
    dsimp only [f,b,y]
    rw [derivative_mul,derivative_X_sub_C_pow,Nat.add_sub_cancel,pow_succ]
    ring
  have hs : 0<(n.succ:ℝ) := by positivity
  have he : 0<eval x r*eval x b := by
    rw [hl,mul_left_comm,←sq]
    exact mul_pos hs (sq_pos_of_ne_zero hr)
  have hb : eval x b≠0 := right_ne_zero_of_mul he.ne'
  have hf : f=y^n*(y*r) := by rw [←mul_assoc,←pow_succ]
  rw [hd,hf,mul_assoc,index_factor (pow_ne_zero n (X_sub_C_ne_zero x))]
  exact simple_term w hr hb he

theorem index_probe (hp : p≠0) (w : ℝ[X]) (x : ℝ) :
    localIndex x p (derivative p*w) =
      if eval x p=0 then 2*(sign (eval x w) : ℤ) else 0 := by
  split
  · rename_i hx
    obtain ⟨r,he,hr⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((rootMultiplicity_pos hp).mpr hx).ne'
    rw [hn] at he
    rw [he]
    exact multiplicity n r w (fun h => hr (dvd_iff_isRoot.mpr h))
  exact index_coprime_at _ ‹_›

end ThreeBody.Space.RootSigns

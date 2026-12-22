import RateFibreFinal

/-! At a lineup three stationary lengths do not suffice. A zero-torque transverse impulse measures the relative bending velocity. -/
namespace Three.RateRigid
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap RateFibre
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


def instant (q u : Triple) :=
  ∃ ω : V ℝ,u.b-u.a=(q.b-q.a) ×₃ ω ∧ u.c-u.b=(q.c-q.b) ×₃ ω

lemma bend (h : inPlane n (q,u)) (l : q.c-q.b=t • (q.b-q.a))
    (z : ∀ w,legal q n w → power u w=0) : u.c-u.b=t • (u.b-u.a) := by
  let A:=(u.c-u.b)-t • (u.b-u.a)
  have b : A ⋆₃ n=0 := by
    unfold A
    rw [sub_dot,mul_dot,
      show (u.c-u.b) ⋆₃ n=0 from h.2.2.2,show (u.b-u.a) ⋆₃ n=0 from h.2.2.1,
      mul_zero,sub_zero]
  have y : legal q n ((-t) • A,A) := by
    refine ⟨?_,by rw [mul_dot,b,mul_zero],b⟩
    change (q.b-q.a) ×₃ ((-t) • A)+(q.c-q.b) ×₃ A=0
    rw [l,cross_scaled,scaled_cross,neg_smul,neg_add_cancel]
  have e:=z _ y
  change (u.b-u.a) ⋆₃ ((-t) • A)+(u.c-u.b) ⋆₃ A=0 at e
  rw [dot_mul,neg_mul,neg_add_eq_sub,←mul_dot,←sub_dot] at e
  by_contra a
  exact (norm_positive (sub_ne_zero.mpr a)).ne' e

lemma rigid (a : q.apart) (h : inPlane n (q,u))
    (z : ∀ w,legal q n w → power u w=0) : instant q u := by
  have k:=sub_ne_zero.mpr a.1.symm
  have x:=(norm_positive k).ne'
  have e : (q.b-q.a) ⋆₃ (u.b-u.a)=0 := by
    rw [dot_comm]
    simpa only [power,dot_zero,add_zero] using
      z (q.b-q.a,0) ⟨by simp [torque,cross_zero,cross_self],h.1,zero_dot _⟩
  by_cases f : (q.b-q.a) ×₃ (q.c-q.b)=0
  · obtain ⟨t,r⟩:=tilt_real k f
    refine ⟨((q.b-q.a) ⋆₃ (q.b-q.a))⁻¹ • ((u.b-u.a) ×₃ (q.b-q.a)),?_,?_⟩
    · rw [cross_scaled,double_cross,e,zero_smul,sub_zero,inv_smul_smul₀ x]
    rw [r,bend h r z,scaled_cross,cross_scaled,double_cross,e,zero_smul,sub_zero,
      inv_smul_smul₀ x]
  have d : det2 (q.b-q.a) (q.c-q.b)≠0 := by
    rw [det2,←cross_sq];exact (norm_positive f).ne'
  refine angular_covector x d e ?_ ?_
  · rw [dot_comm]
    simpa only [power,dot_zero,zero_add] using
      z (0,q.c-q.b) ⟨by simp [torque,cross_zero,cross_self],zero_dot _,h.2.1⟩
  rw [dot_comm (q.c-q.b),dot_comm (q.b-q.a)]
  exact z (q.c-q.b,q.b-q.a) ⟨by
    change (q.b-q.a) ×₃ (q.c-q.b)+(q.c-q.b) ×₃ (q.b-q.a)=0
    rw [cross_flip,neg_add_cancel],h.2.1,h.1⟩

end
end Three.RateRigid

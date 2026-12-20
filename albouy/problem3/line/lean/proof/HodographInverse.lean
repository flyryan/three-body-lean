import HodographParameter

/-! Invert the skew linear operator without any division by angular momentum. -/
namespace Three.Hodograph
noncomputable section
open RealPhase RealPhase.Data RealPhase.Fibre Umbilic Place
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E}
  {N U H n v : V E} {R k s : E}


def resolvent (k s : E) (H n : V E) := k • n + s • (n ×₃ H)

lemma evaluate (n H : V E) (k : E) : resolvent k 0 H n=k • n := by
  rw [resolvent,zero_smul,add_zero]

lemma inverse (h : H ⋆₃ N=0) :
    resolvent k s H (k • N - s • (N ×₃ H))=
      (k^2+s^2*(H ⋆₃ H)) • N := by
  have l : (k • N - s • (N ×₃ H)) ×₃ H =
      k • (N ×₃ H) + (s*(H ⋆₃ H)) • N := by
    rw [cross_flip,cross_diff,neg_sub,cross_scaled,cross_scaled,double_cross,h,
      zero_smul,sub_zero,cross_flip H N,smul_neg,sub_neg_eq_add,smul_smul,add_comm]
  rw [resolvent,l]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  ring

lemma Anchor.solve (a : Motion D k R N U H) (b : Anchor D k N U H n v)
    (y : U-v=s • (N+n)) :
    (k^2+s^2*(H ⋆₃ H)) • N = resolvent k s H (resolvent k s H n) := by
  have h := b.difference
  rw [y,scaled_cross,sum_cross,smul_add,smul_sub] at h
  have e : k • N - s • (N ×₃ H)=resolvent k s H n := by
    rw [resolvent]
    funext l
    have o := congrFun h l
    simp only [Pi.add_apply,Pi.sub_apply] at o ⊢
    linear_combination -o
  rw [←inverse a.normal,e]

end
end Three.Hodograph

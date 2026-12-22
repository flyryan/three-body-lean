import ApsisImageFinal

/-! Normalize a vector in the spin plane or an arbitrary orthogonal direction. -/
namespace Three.ApsisFlood
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisPort ApsisImage PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E : Set (V ℝ)}


lemma norm_dir (n : A≠0) (o : H ⋆₃ A=0) :
    ApsisSheet.unit H (ApsisSheet.ray A) ∧ ApsisSheet.ray A ⋆₃ A=len A := by
  have p:=(length_pos_iff A).mpr n
  have v:len A*len A=A ⋆₃ A:=Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [ApsisSheet.ray,mul_dot,dot_mul,←v,inv_mul_cancel_left₀ p,inv_mul_cancel₀ p]
  · rw [ApsisSheet.ray,dot_mul,o,mul_zero]
  rw [ApsisSheet.ray,mul_dot,←v,inv_mul_cancel_left₀ p]

lemma exposed (g : 0<k) (w : k^2<A ⋆₃ A) (o : H ⋆₃ A=0) :
    ∃ N,ApsisSheet.unit H N ∧ denom k A N<0 ∧
      k^2<(A+(2*k) • ((-1:ℝ) • N)) ⋆₃ (A+(2*k) • ((-1:ℝ) • N)) := by
  have n : A≠0:=fun a=>by rw [a,zero_dot] at w;exact (sq_nonneg k).not_gt w
  obtain ⟨u,q⟩:=norm_dir n o
  have h : 0<len A:=Real.sqrt_pos.mpr (Umbilic.pos n)
  have b : len A*len A=A ⋆₃ A:=Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  have hk : k<len A:=by nlinarith
  refine ⟨(-1:ℝ) • (ApsisSheet.ray A),⟨?_,?_⟩,?_,?_⟩
  · rw [mul_dot,dot_mul,u.1];norm_num
  · rw [dot_mul,u.2,mul_zero]
  · rw [denom,mul_dot,q];linarith
  rw [smul_smul (-1:ℝ) (-1:ℝ),neg_mul_neg,one_mul,one_smul,add_dot,dot_add,dot_add,
    dot_mul,mul_dot,mul_dot,dot_mul,u.1,q,dot_comm A (ApsisSheet.ray A),q]
  nlinarith [mul_pos g h]

end
end Three.ApsisFlood

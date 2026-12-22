import ApsisSheetCoordinates

/-! No nonzero-spin Kepler state is missed by the positive-denominator chart. -/
namespace Three.ApsisSheet
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology 
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot}


def ray (X : V ℝ) := (len X)⁻¹ • X

lemma nonzero (l : H≠0) (a : X ×₃ U=H) : X≠0 := by
  rintro rfl
  exact l (a.symm.trans (zero_cross U))

lemma size_pos (l : H≠0) (a : X ×₃ U=H) : 0<len X :=
  lt_of_le_of_ne (Real.sqrt_nonneg _) ((length_pos_iff X).mpr (nonzero l a)).symm

lemma valid (l : H≠0) (a : X ×₃ U=H) : unit H (ray X) := by
  have n:=(size_pos l a).ne'
  have b:len X*len X=X ⋆₃ X:=Real.mul_self_sqrt (RealPhase.sq_nonneg _)
  constructor
  · rw [ray,mul_dot,dot_mul,←b,inv_mul_cancel_left₀ n,inv_mul_cancel₀ n]
  rw [ray,dot_mul,←a,cross_dot_l,mul_zero]

lemma rel (l : H≠0) (a : X ×₃ U=H) (k : ℝ) : H ⋆₃ recorded k H X U=0 := by
  change H ⋆₃ (U ×₃ H-k • ray X)=0
  rw [dot_sub,dot_mul,dot_comm H (_ ×₃ H),cross_dot_r,(valid l a).2,mul_zero,sub_zero]

lemma price (l : H≠0) (a : X ×₃ U=H) (k : ℝ) :
    denom k (recorded k H X U) (ray X)=(H ⋆₃ H)/len X := by
  change k+ray X ⋆₃ (U ×₃ H-k • ray X)=_
  rw [dot_sub,dot_mul,(valid l a).1,ray,mul_dot,dot_cycle,a]
  rw [div_eq_mul_inv]
  ring

theorem inverse (l : H≠0) (a : X ×₃ U=H) (k : ℝ) :
    let A:=recorded k H X U
    let N:=ray X
    0<denom k A N ∧ place k H A N=X ∧ ApsisMove.speed k H A N=U := by
  dsimp only
  have p:=Umbilic.pos l
  have q:=size_pos l a
  refine ⟨by rw [price l a];exact div_pos p q,?_,?_⟩
  · rw [place,price l a,div_div_eq_mul_div,mul_div_cancel_left₀ _ p.ne',ray,smul_inv_smul₀ q.ne']
  exact ApsisMove.returns p.ne' (by rw [←a,cross_dot_r])

end
end Three.ApsisSheet

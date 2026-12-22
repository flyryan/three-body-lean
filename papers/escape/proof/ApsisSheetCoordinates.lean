import PhaseGlobalFinal

/-! Recover relative Kepler states from a signed radius, an eccentricity vector and a heading. -/
namespace Three.ApsisSheet
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology 
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot}


def unit (H N : V ℝ) := N ⋆₃ N=1 ∧ H ⋆₃ N=0
def denom (k : ℝ) (A N : V ℝ) := k+N ⋆₃ A
def place (k : ℝ) (H A N : V ℝ) := ((H ⋆₃ H)/denom k A N) • N
def recorded (k : ℝ) (H X U : V ℝ) := U ×₃ H-k • ((len X)⁻¹ • X)

lemma prod (l : H≠0) (v : unit H N) (a : denom k A N≠0) :
    place k H A N ×₃ ApsisMove.speed k H A N=H := by
  have y: N ⋆₃ (A+k • N)=denom k A N:=by
    rw [dot_add,dot_mul,v.1,mul_one,denom,add_comm]
  rw [place,ApsisMove.speed,ApsisMove.solve,scaled_cross,cross_scaled,double_cross,
    y,dot_comm N H,v.2,zero_smul,sub_zero,smul_smul,smul_smul]
  have p:0<H ⋆₃ H:=Umbilic.pos l
  rw [show (H ⋆₃ H / denom k A N * (H ⋆₃ H)⁻¹ * denom k A N)=1 by field_simp,one_smul]

lemma absolute (v : unit H N) (a : R≠0) :
    (len (R • N))⁻¹ • R • N=if 0<R then N else -N := by
  have h:len (R • N)=|R|:=by
    rw [len,mul_dot,dot_mul,v.1,mul_one,←pow_two,Real.sqrt_sq_eq_abs]
  rw [h]
  rcases a.lt_or_gt with o|o
  · rw [ite_eq_right o.not_gt,abs_of_neg o,inv_neg,neg_smul,inv_smul_smul₀ a]
  rw [ite_eq_left o,abs_of_pos o,inv_smul_smul₀ a]

lemma read (l : H≠0) (j : H ⋆₃ A=0) (u : unit H N) (a : denom k A N≠0) :
    recorded k H (place k H A N) (ApsisMove.speed k H A N)=
      if 0<denom k A N then A else A+(2*k) • N := by
  have p:=Umbilic.pos l
  have f:=ApsisMove.fits (k:=k) p.ne' j u.2
  rw [Hodograph.eccentric] at f
  rw [recorded,place,absolute u (div_ne_zero p.ne' a)]
  simp only [div_pos_iff_of_pos_left p]
  split
  · exact f
  rw [sub_eq_iff_eq_add.mp f,smul_neg,sub_neg_eq_add,add_assoc,←add_smul,two_mul]

end
end Three.ApsisSheet

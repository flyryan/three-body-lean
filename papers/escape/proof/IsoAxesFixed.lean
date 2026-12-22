import IsoAxesAlong

/-! At fixed size and fixed time constants an axis cannot turn. -/
namespace Three.IsoAxes
noncomputable section
open ZPlane LogPole LinePole
variable {E : Type} [Field E] [CharZero E] {F W : E → E}
  {X U : V E} {a s x : E}


variable (d : Axis F X U a s)
include d

omit [CharZero E] in
lemma Axis.piece (i : Fin 3) : F (X i ^ 2/(X ⋆₃ X))=0 := by
  have h : F (X i)=a*X i := congrFun (d.step.trans d.line) i
  rw [IsoRatio.quotient d.law d.norm,d.length,sq (X i),prodD d.law (X i) (X i),h]
  field_simp [d.norm]
  ring

lemma Axis.fixed (l : Law W) (f : ∀ z,F z=0 → W z=0) (k : W (X ⋆₃ X)=0) :
    W ∘ X=0 := by
  funext i
  change W (X i)=0
  by_cases n : X i=0
  · rw [n,l.zero]
  have p:=f _ (d.piece i)
  rw [IsoRatio.quotient l d.norm,k,mul_zero,zero_div,sub_zero] at p
  have q:=(div_eq_zero_iff.mp p).resolve_right d.norm
  rw [powerD l] at q
  norm_num at q
  exact q.resolve_left n

omit [CharZero E] in
lemma Axis.hold (l : Law W) (p : W ∘ X=0) (v : W ∘ U=0) : W a=0 := by
  rw [d.line,dif_smul l,p,smul_zero,add_zero] at v
  exact (smul_eq_zero.mp v).resolve_right d.ne

end
end Three.IsoAxes

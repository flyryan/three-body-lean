import PhaseLowerFinal

/-! The ideal cut by all independent changes in two fixed lengths. -/
namespace Three.PhaseUpper
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def spanMap (t : Edge) (w : Bool → V ℝ) : R →+* R :=
  eval₂Hom C (joined t ((X (.inl 0) : R) • (C ∘ w false)) ((X (.inr 0) : R) • (C ∘ w true)))

lemma readSpan (q : Point) :
    (eval q).comp (spanMap t w)=eval (spanOf t w (q (.inl 0)) (q (.inr 0))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,spanMap,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,spanMap,eval₂Hom_X',eval_X]
  have e (v : V ℝ) : eval q ∘ (C ∘ v)=v := funext fun _ => eval_C _
  have u:=read_joined (eval q) t
    ((X (.inl 0) : R) • (C ∘ w false)) ((X (.inr 0) : R) • (C ∘ w true))
  rw [smap,smap,eval_X,eval_X,e,e] at u
  exact congrFun u i

lemma span_iff {f : R} :
    f∈RingHom.ker (spanMap t w) ↔ ∀ a b, eval (spanOf t w a b) f=0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro e a b
    let q : Point:=Sum.elim (fun _=>a) (fun _=>b)
    have v:=DFunLike.congr_fun (readSpan (t:=t) (w:=w) q) f
    rw [RingHom.comp_apply,e,map_zero] at v
    exact v.symm
  intro u
  apply MvPolynomial.funext
  intro q
  rw [map_zero,←RingHom.comp_apply,readSpan]
  exact u _ _

end
end Three.PhaseUpper

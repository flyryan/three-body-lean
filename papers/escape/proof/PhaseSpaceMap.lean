import PhaseSpaceAxes

/-! A polynomial parametrization of the three-dimensional space of aligned positions. -/
namespace Three.PhaseSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch MvPolynomial SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot} {S : Set Snapshot} {t : Edge}
  {j : Bool} {P : Ideal R} {q : Point} {w : Bool → V ℝ}


def table (t : Edge) (j : Bool) (ℓ : V ℝ) (a : R) (u : V R) : Idx → R :=
  if j then joined t ((C ∘ ℓ) ×₃ u) (a • (C ∘ ℓ))
  else joined t (a • (C ∘ ℓ)) ((C ∘ ℓ) ×₃ u)

lemma read_table (q : Point) (a : R) (u : V R) :
    eval q ∘ table t j ℓ a u=frame t j ℓ (eval q a) (eval q ∘ u) := by
  have e : eval q ∘ (C ∘ ℓ)=ℓ:=funext fun _=>eval_C _
  cases j <;> simp only [table,frame,Bool.false_eq_true,ite_false,ite_true,
    read_joined,smap,map_cross,e]

def straight (t : Edge) (j : Bool) (ℓ : V ℝ) : R →+* R :=
  eval₂Hom C (table t j ℓ (X (.inr 0)) (fun i=>X (.inl i)))

lemma read_straight (q : Point) :
    (eval q).comp (straight t j ℓ)=eval (frame t j ℓ (q (.inr 0)) (fun i=>q (.inl i))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,straight,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,straight,eval₂Hom_X',eval_X]
  have u:=read_table (t:=t) (j:=j) (ℓ:=ℓ) q (X (.inr 0)) (fun i=>X (.inl i))
  rw [eval_X,show eval q ∘ (fun i:Fin 3=>X (.inl i))=fun i=>q (.inl i) from
    funext fun i=>eval_X _] at u
  exact congrFun u i

lemma straight_iff (l : ℓ≠0) {f : R} :
    f ∈ RingHom.ker (straight t j ℓ) ↔ ∀ q,Aligned t j ℓ q → eval q f=0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro v q e
    obtain ⟨a,u,rfl⟩:=covers l e
    have h:=DFunLike.congr_fun (read_straight (t:=t) (j:=j) (ℓ:=ℓ)
      (Sum.elim u (fun _=>a))) f
    rw [RingHom.comp_apply,v,map_zero] at h
    exact h.symm
  intro h
  apply MvPolynomial.funext
  intro q
  rw [map_zero,←RingHom.comp_apply,read_straight]
  exact h _ (fits _ _ _ _ _)

end
end Three.PhaseSpace

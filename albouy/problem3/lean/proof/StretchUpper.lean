import StretchSlice

/-! Free rescaling gives a chain of two strict prime inclusions up to the ideal of a point. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
variable {w : Bool → V ℝ}

def sliceMap (t : Edge) (w : Bool → V ℝ) : R →+* R :=
  eval₂Hom C (joined t (C ∘ w false) ((X (.inl 0) : R) • (C ∘ w true)))

lemma readSlice (q : Point) :
    (eval q).comp (sliceMap t w)=eval (spanOf t w 1 (q (.inl 0))) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,sliceMap,eval₂Hom_C,eval_C,eval_C]
  intro i
  rw [RingHom.comp_apply,sliceMap,eval₂Hom_X',eval_X]
  have e (v : V ℝ) : eval q ∘ (C ∘ v)=v := funext fun _ => eval_C _
  have u := read_joined (eval q) t (C ∘ w false) ((X (.inl 0) : R) • (C ∘ w true))
  rw [smap,eval_X,e,e] at u
  rw [spanOf,one_smul]
  exact congrFun u i

lemma slice_iff {f : R} :
    f∈RingHom.ker (sliceMap t w) ↔ ∀ b, eval (spanOf t w 1 b) f=0 := by
  rw [RingHom.mem_ker]
  constructor
  · intro e b
    have v := DFunLike.congr_fun (readSlice (t:=t) (w:=w) (fun _ => b)) f
    rw [RingHom.comp_apply,e,map_zero] at v
    exact v.symm
  intro u
  apply MvPolynomial.funext
  intro q
  rw [map_zero,←RingHom.comp_apply,readSlice]
  exact u _

lemma test_axis (t : Edge) (w : Bool → V ℝ) (j : Bool) (i) (a b : ℝ) :
    eval (spanOf t w a b) (Axial.axis t j X i-C (w j i))=
      (if j then b else a)*w j i-w j i := by
  rw [map_sub,eval_C]
  have k := hom (eval (spanOf t w a b)) t j X
  rw [show eval (spanOf t w a b) ∘ (X : Idx → R)=spanOf t w a b from funext eval_X] at k
  refine congrArg (· - w j i) ((congrFun k i).trans ?_)
  have u := base_alt t (a • w false) (b • w true)
  cases j
  · exact congrFun u.1 i
  exact congrFun u.2 i

theorem upper (p : (positionEquations S).IsPrime) (n : ∀ j, w j≠0)
    (b : fills t w S) : (positionEquations S).height≤4 := by
  let P := RingHom.ker (sliceMap t w)
  let Q := RingHom.ker (eval (spanOf t w 1 1))
  have h : P.IsPrime := RingHom.ker_isPrime _
  have v : Q.IsPrime := RingHom.ker_isPrime _
  have x : positionEquations S<P := by
    refine lt_of_le_not_ge (fun f i => slice_iff.mpr (b f i 1)) ?_
    intro e
    obtain ⟨i,k⟩ := Function.ne_iff.mp (n false)
    have l : Axial.axis t false X i-C (w false i)∈P :=
      slice_iff.mpr fun a => by rw [test_axis];simp
    have r := b _ (e l) 0 0
    rw [test_axis] at r
    exact k (by simpa using r)
  have y : P<Q := by
    refine lt_of_le_not_ge (fun _ i => slice_iff.mp i 1) ?_
    intro e
    obtain ⟨i,k⟩ := Function.ne_iff.mp (n true)
    have l : Axial.axis t true X i-C (w true i)∈Q := by
      rw [RingHom.mem_ker,test_axis];simp
    have r := slice_iff.mp (e l) 0
    rw [test_axis] at r
    exact k (by simpa using r)
  have q := Ideal.height_add_one_le_of_lt_of_isPrime x
  have u := (Ideal.height_add_one_le_of_lt_of_isPrime y).trans (Freedom.position_bound v)
  have l : P.height≤5 := (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp (by
    rw [show (5:ℕ∞)+1=6 by norm_num];exact u)
  exact (ENat.add_le_add_iff_right (show (1:ℕ∞)≠⊤ by simp)).mp (by
    rw [show (4:ℕ∞)+1=5 by norm_num];exact q.trans l)

end
end Three.Stretch

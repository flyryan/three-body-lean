import DoubleProduct

/-! Select a transcendence basis among the input letters. Each block
of that basis is free on the ordinary level, so has size at most eight. -/
namespace Three.DoubleDimension
noncomputable section
open RealPhase RealPhase.Data MvPolynomial DoubleCode DoubleProduct FastHead
open Cardinal
variable {S : Set Snapshot} {m : Data} {ι : Type} [Fintype ι]

abbrev ring (S : Set Snapshot) := Code ⧸ laws S
abbrev proj (S : Set Snapshot) := Ideal.Quotient.mk (laws S)

omit [Fintype ι] in
lemma pass (S : Set Snapshot) (w : ι → Code) (f : MvPolynomial ι ℝ) :
    aeval (proj S ∘ w) f=proj S (eval₂Hom C w f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,eval₂Hom_C]
    exact (Ideal.Quotient.mk_algebraMap ℝ (laws S) c).symm
  | add a b h k => rw [map_add,h,k,map_add,map_add]
  | mul_X a j h => rw [map_mul,h,aeval_X,map_mul,eval₂Hom_X',map_mul];rfl

omit [Fintype ι] in
lemma independent {w : ι → Code} (h : Radial.Free C (laws S) w) :
    AlgebraicIndependent ℝ (proj S ∘ w) := by
  refine algebraicIndependent_iff.mpr fun f t => h f ?_
  rw [pass] at t
  exact Ideal.Quotient.eq_zero_iff_mem.mp t

omit [Fintype ι] in
lemma one_block (H : Region m S) (d : Fin 2) (j : ι → Symbols)
    (u : AlgebraicIndependent ℝ (fun x => proj S (X (some (d,j x))))) :
    Radial.Free sc (equationsOf S) (symbols ∘ j) := by
  let w (x) : Code := X (some (d,j x))
  intro f y
  apply algebraicIndependent_iff.mp (show AlgebraicIndependent ℝ (proj S ∘ w) from u)
  rw [pass,proj,Ideal.Quotient.eq_zero_iff_mem]
  intro t r hr
  have k : Sampled.point t r (eval₂Hom C w f) =
      RealPhase.observe (relative (r d)) (eval₂Hom sc (symbols ∘ j) f) := by
    clear y
    induction f using MvPolynomial.induction_on with
    | C c => rw [eval₂Hom_C,eval₂Hom_C,Sampled.point,eval_C,read_scalar (H.valid _ (hr d))]
    | add a b l h => rw [map_add,map_add,l,h,map_add,map_add]
    | mul_X a x h =>
      rw [map_mul,map_mul,h,eval₂Hom_X',map_mul,eval₂Hom_X',map_mul]
      simp only [w,Sampled.point,eval_X]
      rfl
  exact k.trans (y _ ⟨_,hr d,rfl⟩)

def which (j : Sampled.Var 2) := j.map Prod.fst

theorem count (H : Region m S) (height : (equationsOf S).height=4) (j : ι → Sampled.Var 2)
    (k : AlgebraicIndependent ℝ (fun x => proj S (X (j x)))) : Fintype.card ι ≤ 17 := by
  classical
  let l (x : ι) := which (j x)
  have time : Fintype.card {x // l x=none} ≤ 1 := by
    have n (x : {x // l x=none}) : j x.val=none := by
      have h := x.property
      simp [l,which] at h
      exact h
    apply Fintype.card_le_one_iff.mpr
    intro x y
    apply Subtype.ext
    apply k.injective
    simp only [n x,n y]
  have part (d : Fin 2) : Fintype.card {x // l x=some d} ≤ 8 := by
    have letter (x : {x // l x=some d}) : ∃ e,j x.val=some (d,e) := by
      have h := x.property
      unfold l which at h
      cases u : j x.val with
      | none => simp [u] at h
      | some z =>
        simp [u] at h
        exact ⟨z.2,by rw [←h]⟩
    choose e he using letter
    have p := k.comp (fun x : {x // l x=some d} => x.val) Subtype.val_injective
    simp only [Function.comp_def,he] at p
    by_contra! n
    have a := ExitDimension.total 3 H.prime (one_block H d e p) (by omega)
    rw [height] at a
    norm_num at a
  rw [←Fintype.card_congr (Equiv.sigmaFiberEquiv l),Fintype.card_sigma,Fintype.sum_option,
    Fin.sum_univ_two]
  exact Nat.add_le_add time (Nat.add_le_add (part 0) (part 1))

theorem bound (H : Region m S) (e : S.Nonempty) (height : (equationsOf S).height=4)
    {w : ι → Code} (u : Radial.Free C (laws S) w) : Fintype.card ι ≤ 17 := by
  classical
  let := prime H e
  let x : Sampled.Var 2 → ring S := fun j => proj S (X j)
  let T := Algebra.adjoin ℝ (Set.range x)
  have all (z : ring S) : z ∈ T := by
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    induction f using MvPolynomial.induction_on with
    | C c => exact T.algebraMap_mem c
    | add a b h k => rw [map_add];exact T.add_mem h k
    | mul_X a j h =>
      rw [map_mul]
      exact T.mul_mem h (Algebra.subset_adjoin (Set.mem_range_self (f:=x) j))
  let : Algebra.IsAlgebraic T (ring S) :=
    ⟨fun z => isAlgebraic_algebraMap (R:=T) (A:=ring S) ⟨z,all z⟩⟩
  obtain ⟨t,h,b⟩ := exists_isTranscendenceBasis_subset (R:=ℝ) (Set.range x)
  let := ((Set.finite_range x).subset h).fintype
  choose j hj using fun y : t => h y.property
  have r : AlgebraicIndependent ℝ (fun y : t => proj S (X (j y))) := by
    change AlgebraicIndependent ℝ (fun y : t => x (j y))
    simp_rw [hj]
    exact b.1
  have a := (independent u).cardinalMk_le_trdeg
  rw [←b.cardinalMk_eq_trdeg,mk_fintype,mk_fintype] at a
  exact (Nat.cast_le.mp a).trans (count H height j r)

theorem complete (H : Region m S) (e : S.Nonempty) (height : (equationsOf S).height=4)
    {P : Ideal Code} (l : laws S ≤ P) {w : DoubleScale.Labels → Code}
    (u : Radial.Free C P w) : P ≤ laws S := by
  intro f h
  by_contra n
  have a := bound H e height (Radial.lift (prime H e) l h n u)
  norm_num [DoubleScale.Labels,DoubleFinite.Index,DoublePanel.Five] at a

end
end Three.DoubleDimension

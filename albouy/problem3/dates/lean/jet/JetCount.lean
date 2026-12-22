import JetDates

/-! The converse needs the dimension count for phase functions, not
just Cartesian polynomials: high derivatives involve inverse lengths. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data MvPolynomial Cardinal

section
local instance : Algebra ℝ Phase := sc.toAlgebra
local instance : Algebra CartesianRing Phase := cartIn.toAlgebra

private theorem dimension : Algebra.trdeg ℝ Phase = 12 := by
  let : IsScalarTower ℝ CartesianRing Phase :=
    IsScalarTower.of_algebraMap_eq fun r => (cart_c r).symm
  let : FaithfulSMul CartesianRing Phase :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr cartIn_inj
  have : Algebra.IsAlgebraic CartesianRing Phase := by
    constructor
    intro x
    obtain ⟨u,h,a,b⟩ := denom_cart x
    rw [mul_comm] at b
    exact IsAlgebraic.of_mul h.mem_nonZeroDivisors a.isAlgebraic b.isAlgebraic
  rw [← trdeg_add_eq ℝ CartesianRing,trdeg_eq_zero (R:=CartesianRing),add_zero]
  simp [CartesianRing,MvPolynomial.trdeg_of_isDomain,Idx]

private lemma number {ι : Type} [Fintype ι] {v : ι → Phase} {P : Ideal Phase}
    (a : Three.Radial.Free sc P v) : Fintype.card ι ≤ 12 := by
  have k : AlgebraicIndependent ℝ v := by
    apply algebraicIndependent_iff.mpr
    intro p h
    rw [aeval_eq_eval₂Hom] at h
    exact a p (h.symm ▸ P.zero_mem)
  have j := k.cardinalMk_le_trdeg
  rw [dimension,mk_fintype] at j
  exact_mod_cast j
end

/-- The prime-chain argument of `Radial.bound`, with the count taken
in the full distance lift. -/
lemma phase_bound (k : ℕ) {ι : Type} [Fintype ι] {P : Ideal Phase} {v : ι → Phase}
    (p : P.IsPrime) (a : Three.Radial.Free sc P v) (n : 12 ≤ Fintype.card ι+k) :
    P.height ≤ ↑k := by
  induction k generalizing ι P with
  | zero =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,h,b⟩ := Set.exists_of_ssubset (show (Q : Set Phase) ⊂ (P : Set Phase) from t)
    have u := number (Three.Radial.lift q t.le h b a)
    rw [Fintype.card_option] at u
    omega
  | succ k ih =>
    apply Ideal.height_le_iff.mpr
    intro Q q t
    obtain ⟨z,h,b⟩ := Set.exists_of_ssubset (show (Q : Set Phase) ⊂ (P : Set Phase) from t)
    have u := ih q (Three.Radial.lift q t.le h b a) (by rw [Fintype.card_option]; omega)
    rw [Nat.cast_succ]
    exact lt_of_le_of_lt u ((ENat.add_one_le_iff (by simp : (k:ℕ∞) ≠ ⊤)).mp le_rfl)

variable {n : ℕ} {I : Set ℝ} {p w : ℝ → Triple} {s : ℝ} {l : Level}
  {r : Fin (n+1) → ℝ}

def Single (I : Set ℝ) (p : ℝ → Triple) :=
  ∀ g : MvPolynomial (Fin 8) ℝ, (∀ t ∈ I, eval (record p t) g = 0) → g = 0

private lemma single {κ : Type}
    (m : ∀ P : Test κ (n+1), (∀ u s t, t ∈ Sampled.times I s r →
      eval (mark u (sampleAt p s r t)) P = 0) → P = 0) : Single I p := by
  intro g a
  let slot (j : Fin 8) : Vars κ (n+1) := .inr (0,j)
  have inj : Function.Injective slot := by intro j h; simp [slot]
  apply rename_injective slot inj
  rw [map_zero]
  apply m
  intro u s t j
  have e : mark u (sampleAt p s r t) ∘ slot = record p (s+r 0*t) := rfl
  rw [eval_rename,e]
  exact a (s+r 0*t) (j 0)

lemma Moving.single (m : Moving I p r) : Single I p :=
  OneJet.single (κ:=Bool) (r:=r) fun P a => m P fun s t j => a _ s t j

lemma Fixed.single (m : Fixed I p s r) : Single I p :=
  OneJet.single (κ:=Unit) (r:=r) fun P a => m P fun t j => a _ s t j

lemma Single.reflect (m : Single I p) (c : data.CartesianMotion I p w)
    (i : s ∈ I) (k : (p s,w s) ∈ shell l) :
    cartEquations (Trace.arc I p w) = cartEquations (shell l) := by
  have sub : Trace.arc I p w ⊆ shell l := by
    rintro _ ⟨t,j,rfl⟩
    exact (data.shell_real _ _).2.1 c i j k
  have free : Three.Radial.Free sc (equationsOf (Trace.arc I p w)) scalar := by
    intro g a
    apply m
    intro t j
    let y := (p t,w t)
    have v : data.Valid y := Trace.valid c _ (Trace.holds j)
    have e : (observe (relative y)).comp (eval₂Hom sc scalar) = eval (rows y) := by
      apply MvPolynomial.ringHom_ext
      · intro z; rw [RingHom.comp_apply,eval₂Hom_C,read_scalar v,eval_C]
      intro z; rw [RingHom.comp_apply,eval₂Hom_X',eval_X]; rfl
    rw [reading_on c j,← e]
    exact Trace.on_arc.mp a _ j
  have t := phase_bound 4 ((same_prime sub).mp (Trace.arc_prime c i)) free (by simp)
  rw [← cartesian_count (Trace.valid c)] at t
  have u : cartEquations (shell l) ≤ cartEquations (Trace.arc I p w) :=
    fun _ e _ b => e _ (sub b)
  have h := (data.shell_real l.1 l.2).2.2.2
  by_contra ne
  exact (by decide : ¬ (5:ℕ∞) ≤ 4)
    ((Patch.strict_cost h.1 h.2 (lt_of_le_of_ne u (Ne.symm ne))).trans (by simpa using t))

lemma Moving.distinct (m : Moving I p r) : Function.Injective r := by
  intro i j e
  have a := m (MvPolynomial.X (.inr (i,0)) - MvPolynomial.X (.inr (j,0)))
    (fun _ _ _ => by simp [mark,sampleAt,e])
  have b := MvPolynomial.X_injective (sub_eq_zero.mp a)
  simpa using b

lemma Fixed.required (f : Fixed I p s r) : (∀ i, r i ≠ 0) ∧ Function.Injective r := by
  constructor
  · intro i e
    let a := record p s 0
    have b := f (MvPolynomial.X (.inr (i,0)) - MvPolynomial.C a)
      (fun _ _ => by simp [mark,sampleAt,e,a])
    have u := congrArg (eval (fun _ => a+1)) b
    simp at u
  intro i j e
  have a := f (MvPolynomial.X (.inr (i,0)) - MvPolynomial.X (.inr (j,0)))
    (fun _ _ => by simp [mark,sampleAt,e])
  simpa using MvPolynomial.X_injective (sub_eq_zero.mp a)

theorem Rich.iff_single (h : Rich l) (c : data.CartesianMotion I p w)
    (i : s ∈ I) (k : (p s,w s) ∈ shell l) :
    Single I p ↔ cartEquations (Trace.arc I p w) = cartEquations (shell l) :=
  ⟨fun m => m.reflect c i k,fun d =>
    (h.windows c i k d (Function.injective_of_subsingleton (fun _ : Fin 1 => (0:ℝ)))).single⟩

theorem Rich.iff_windows (h : Rich l) (c : data.CartesianMotion I p w)
    (i : s ∈ I) (k : (p s,w s) ∈ shell l) (b : Fin (n+1) → ℝ) :
    Moving I p b ↔ Function.Injective b ∧
      cartEquations (Trace.arc I p w) = cartEquations (shell l) :=
  ⟨fun m => ⟨m.distinct,m.single.reflect c i k⟩,fun a => h.windows c i k a.2 a.1⟩

theorem Rich.universal (h : Rich l) :
    ∃ I p w, data.CartesianMotion I p w ∧ (0:ℝ) ∈ I ∧ (p 0,w 0) ∈ shell l ∧
      ∀ n (b : Fin (n+1) → ℝ), Moving I p b ↔ Function.Injective b := by
  obtain ⟨z,k,⟨I,p,w,i,e,c⟩,g⟩ := h.catalogue (fun (_ : Unit) (_ : Fin 1) => (1:ℝ))
    (fun _ _ => one_ne_zero) (fun _ => Function.injective_of_subsingleton _)
  have a : (p 0,w 0) ∈ shell l := e.symm ▸ k
  have d := (g c i e ()).single.reflect c i a
  exact ⟨I,p,w,c,i,a,fun _ b => (h.iff_windows c i a b).trans (and_iff_left d)⟩

end
end Three.OneJet

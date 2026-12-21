module

public import RealPatch.Uniform

@[expose] public section
namespace LineCurve
noncomputable section
open scoped Matrix Classical
open RealPatch Set Filter MvPolynomial


variable {α ι : Type}

theorem integral {W : Window α} {x : α→ι→ℝ} {y : ι→ℝ}
    (h : ∀ i,W.sends (fun a=>x a i) (y i)) (p : MvPolynomial ι ℤ) :
    W.sends (fun a=>aeval (x a) p) (aeval y p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C,Algebra.algebraMap_eq_smul_one]
    simpa using W.rat (r:ℚ)
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp => simp only [map_mul,aeval_X];exact hp.mul (h i)

/-- A multiplicative avoidance condition can be imposed before selecting
one real evaluation. The auxiliary inputs form an arbitrary finite set. -/
theorem select [Finite ι] (w : α→ι→ℝ) (good : MvPolynomial ι ℤ→Prop)
    (mul : ∀ p q,good p → good q → good (p*q)) (unit : good 1)
    {S : Set (α→ℝ)} (hf : S.Finite)
    (test : ∀ (W : Window α), (∀ f∈S, W.present f) →
      ∀ y : ι→ℝ, (∀ i, W.sends (fun a=>w a i) (y i)) →
        (∀ p: MvPolynomial ι ℤ,good p → aeval y p≠0) → False) :
    ∃ p, good p ∧ ∀ a, aeval (w a) p=0 := by
  classical
  by_contra hn
  let G : Filter α :=
    { sets := {T | ∃ p : MvPolynomial ι ℤ, good p ∧ ∀ a, aeval (w a) p≠0 → a∈T}
      univ_sets := ⟨1,unit,fun a _=>mem_univ a⟩
      sets_of_superset := by
        rintro A B ⟨p,t,u⟩ k
        exact ⟨p,t,fun a z=>k (u a z)⟩
      inter_sets := by
        rintro A B ⟨p,t,u⟩ ⟨q,s,v⟩
        refine ⟨p*q,mul p q t s,?_⟩
        intro a z
        rw [map_mul] at z
        exact ⟨u a (left_ne_zero_of_mul z),v a (right_ne_zero_of_mul z)⟩ }
  have : G.NeBot := by
    rw [Filter.neBot_iff]
    intro e
    have g : ∅∈G:=by rw [e];exact mem_bot
    obtain ⟨p,t,u⟩:=g
    exact hn ⟨p,t,fun a=>Classical.byContradiction (fun z=>u a z)⟩
  let l:=Ultrafilter.of G
  obtain ⟨K,u,⟨o⟩⟩:=small ((hf.union (finite_range (fun i a=>w a i))).image (lift l))
  let W : Window α:=⟨l,K,o⟩
  have e : ∀ f∈S,W.present f:=fun f j=>u ⟨f,Or.inl j,rfl⟩
  have v (i : ι) : W.present (fun a=>w a i) := u ⟨_,Or.inr ⟨i,rfl⟩,rfl⟩
  choose y hy using fun i=>W.value (v i)
  apply test W e y hy
  intro p s j
  have d : ∀ᶠ a in l.toFilter, aeval (w a) p≠0:=
    Ultrafilter.of_le G (show {a | aeval (w a) p≠0}∈G from ⟨p,s,fun _ k=>k⟩)
  have k:=((integral hy p).eq W.zero).mp j
  obtain ⟨_,a,b⟩:=(d.and k).exists
  exact a b

end

end LineCurve

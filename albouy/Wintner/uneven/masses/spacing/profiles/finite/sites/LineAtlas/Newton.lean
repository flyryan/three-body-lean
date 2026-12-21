module

public import LineAtlas.Axis

@[expose] public section
namespace LineAtlas
noncomputable section
open scoped Matrix Classical
open LineGrid LineChart LineGuard LineSite


open Polynomial
variable {A : ValuationSubring ℝ} {x y : ℝ} {d e : ℕ}
variable {ι : Type} [DecidableEq ι] {s : Finset ι} {t : ι → ℝ} {r : ι→FieldAt A}

/-- Interpolation at lifts with distinct residues. If all the data
vanish after reduction, so does the homogeneous evaluation of the
polynomial at any reduced pair, including the point at infinity. -/
lemma vanish_on (p : Pair A x) (f : ℝ[X]) (h : f.natDegree≤d)
    (u : d<s.card) (v : ∀ i,Over A (t i) (r i)) (j : Function.Injective r)
    (q : ∀ i∈s,Over A (f.eval (t i)) 0) : Over A (p.w^d*f.eval x) 0 := by
  induction d generalizing f s with
  | zero =>
    obtain ⟨i,a⟩:=Finset.card_pos.mp u
    rw [eq_C_of_natDegree_le_zero h] at q ⊢
    simpa using q i a
  | succ d ih =>
    obtain ⟨i,a⟩:=Finset.card_pos.mp (show 0<s.card by omega)
    let g:=f /ₘ (X-C (t i))
    have gh : g.natDegree≤d:=by
      unfold g
      rw [natDegree_divByMonic f (monic_X_sub_C _),natDegree_X_sub_C]
      omega
    have eq (z : ℝ) : f.eval z=f.eval (t i)+(z-t i)*g.eval z := by
      have k:=modByMonic_add_div f (X-C (t i))
      rw [modByMonic_X_sub_C_eq_C_eval] at k
      simpa only [eval_add,eval_C,eval_mul,eval_sub,eval_X] using
        congrArg (Polynomial.eval z) k.symm
    have rem : Over A (p.w^d*g.eval x) 0 := by
      apply ih (s:=s.erase i) g gh
      · rw [Finset.card_erase_of_mem a];omega
      intro k b
      obtain ⟨n,m⟩:=Finset.mem_erase.mp b
      have w:=(v k).sub (v i)
      have l:=sub_ne_zero.mpr (j.ne n)
      refine (((q k m).sub (q i a)).div w l).congr ?_ (by simp)
      rw [eq (t k),add_sub_cancel_left,mul_div_cancel_left₀ _ (w.nonzero l)]
    refine ((p.small (q i a) (d+1)).add ((p.offset (v i)).mul rem)).congr ?_ (by simp)
    rw [eq x,pow_succ]
    ring

end

end LineAtlas

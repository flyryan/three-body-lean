module

public import LineSign.Above

@[expose] public section
namespace LineSign.Pencil

variable {U V S : ℝ}

lemma bounds (hu : 0<U) (hs : 0<S)
    (out : 0≤atPoint U (1+U*S) m.first) (inside : 0≤atPoint U (1+U*S) m.third) :
    2*U<3 ∧ 2*S<5 := by
  have b : 2*U<3 := by
    by_contra! e
    have g:=Read.pos outer_negm_first (Gates.outer_covers hu hs (by linarith))
    rw [Read.neg,neg_pos] at g
    exact g.not_ge out
  refine ⟨b,?_⟩
  by_contra! e
  have g:=Read.pos inner_negm_third (Gates.inner_covers hu hs b (by linarith))
  rw [Read.neg,neg_pos] at g
  exact g.not_ge inside

lemma lower (hu : 0<U) (hs : 0<S) (bv : 2*U<3) (bs : 2*S<5)
    (out : 0≤atPoint U (1+U*S) m.first) : 0<atPoint U (1+U*S) flat := by
  by_cases e : 12*U<11
  · exact Read.pos slim_flat (Gates.slim_covers hu hs e bs)
  by_cases l : 3*S<5
  · exact Read.pos broad_flat (Gates.broad_covers hu hs bv l)
  have g:=Read.pos corner_negm_first
    (Gates.corner_covers hu hs bv bs (by linarith) (by linarith))
  rw [Read.neg,neg_pos] at g
  exact False.elim (g.not_ge out)

lemma upper (hu : 0<U) (hs : 0<S) (bv : 2*U<3) (bs : 2*S<5) (x : ℝ) :
    0<quadratic U (1+U*S) x ∨ cubic U (1+U*S) x<0 := by
  by_cases ht : 1<6*U
  · have g:=Read.pos trunk_barrier (Gates.trunk_covers hu hs bv bs ht)
    exact Or.inl (full (Read.pos plain_quad0 (Gates.positive hu (by positivity))) g x)
  have h:=Gates.tip_covers hu hs (by linarith) bs
  rcases le_total (atPoint U (1+U*S) shift*x) 26 with g|g
  · exact Or.inl (left h g)
  · exact Or.inr (right h (lt_add_of_pos_right _ (by positivity)) g)

/-- The tests require just two nonnegative masses from the candidate ray.
No restriction on the signed time scale x. -/
theorem separation (hu : 0<U) (hv : 1<V)
    (out : 0≤atPoint U V m.first) (inside : 0≤atPoint U V m.third) :
    0<atPoint U V flat ∧ ∀ x : ℝ, 0<quadratic U V x ∨ cubic U V x<0 := by
  let S:=(V-1)/U
  have hs : 0<S:=div_pos (sub_pos.mpr hv) hu
  have he : V=1+U*S:=by rw [show U*S=V-1 from mul_div_cancel₀ _ hu.ne']; ring
  rw [he] at out inside ⊢
  have b:=bounds hu hs out inside
  exact ⟨lower hu hs b.1 b.2 out,upper hu hs b.1 b.2⟩

end LineSign.Pencil

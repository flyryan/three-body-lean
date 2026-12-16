module

public import ThreeBody.SpatialTurningSubstitute

/-! # Counting simultaneous real solutions by a separating projection -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {m n d : ℕ} {f g : ℝ[X][X]} {t : ℝ}

lemma Limits.of_finite_tests {α : Type*} {P : α → Prop}
    (h : ∀ S : Finset α, (∀ p ∈ S, P p) → S.card ≤ d) : Limits P d := by
  by_cases hh : {x | P x}.Finite
  · exact ⟨hh.toFinset,h _ (by simp),fun x hx => hh.mem_toFinset.mpr hx⟩
  obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq hh (d+1)
  exact False.elim (Nat.not_succ_le_self _ (he ▸ h S (fun _ hx => hs hx)))

/-- Intercept of the line through a candidate pair at slope `s`. -/
def project (s : ℝ) (p : ℝ × ℝ) := p.1 - s*p.2

lemma choose_slope (S : Finset (ℝ × ℝ)) {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ s : ℝ, p.eval s ≠ 0 ∧ Set.InjOn (project s) (↑S : Set (ℝ × ℝ)) := by
  let bad := (S ×ˢ S).image fun z => (z.1.1-z.2.1)/(z.1.2-z.2.2)
  obtain ⟨s,hs⟩ := Finset.exists_notMem (bad ∪ p.roots.toFinset)
  simp only [Finset.mem_union,Multiset.mem_toFinset,mem_roots hp,IsRoot,not_or] at hs
  refine ⟨s,hs.2,?_⟩
  intro x hx y hy he
  unfold project at he
  by_cases hh : x.2=y.2
  · rw [hh] at he
    exact Prod.ext (by linarith) hh
  exact False.elim (hs.1 (Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,
    (div_eq_iff (sub_ne_zero.mpr hh)).mpr (by dsimp; linarith)⟩))

def pencil (f : ℝ[X][X]) (t : ℝ) := replaceFirst (C (C t) + C X * X) f

def shear (f : ℝ[X][X]) (s : ℝ) := replaceFirst (C X + C (C s) * X) f

lemma Grade.shear_bound (hf : Grade f m) (s : ℝ) : Grade (shear f s) m :=
  hf.replace (X_left.add ((scalar s).mul X_right))

lemma shear_eval (f : ℝ[X][X]) (s x y : ℝ) :
    (atParam (shear f s) x).eval y = (atParam f (x+s*y)).eval y := by
  rw [shear,substitute]
  simp [atParam]

lemma pencil_at (f : ℝ[X][X]) (s t : ℝ) :
    atParam (pencil f t) s = atParam (shear f s) t := by
  apply Polynomial.funext
  intro y
  rw [shear_eval,pencil,substitute]
  simp [atParam]

lemma pencil_zero (f : ℝ[X][X]) (t : ℝ) : atParam (pencil f t) 0 = atParam f t := by
  apply Polynomial.funext
  intro y
  rw [pencil_at,shear_eval,zero_mul,add_zero]

/-- Count pairs by projecting along a slope that separates any given finite
test set. A single nonvanishing specialization suffices for the entire plane. -/
theorem count_pairs (hf : Grade f m) (hg : Grade g n) (hm : m ≠ 0)
    (he : resultant (atParam f t) (atParam g t) m n ≠ 0) :
    Limits (fun p : ℝ × ℝ => (atParam f p.1).eval p.2 = 0 ∧
      (atParam g p.1).eval p.2 = 0) (m*n) := by
  have ha : resultant (pencil f t) (pencil g t) m n ≠ 0 := by
    intro h
    have hh := congrArg (eval 0) h
    rw [resultant_at,pencil_zero,pencil_zero,eval_zero] at hh
    exact he hh
  apply Limits.of_finite_tests
  intro S hS
  obtain ⟨s,hs,hj⟩ := choose_slope S ha
  rw [resultant_at,pencil_at,pencil_at,←resultant_at] at hs
  have hne : resultant (shear f s) (shear g s) m n ≠ 0 :=
    fun h => hs (by rw [h,eval_zero])
  have hd := projection_degree (hf.shear_bound s) (hg.shear_bound s) m n
  rw [Nat.mul_comm n m] at hd
  let p := resultant (shear f s) (shear g s) m n
  have hle : p.roots.toFinset.card ≤ m*n :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hd.trans (by omega)))
  refine (Finset.card_le_card_of_injOn (project s) ?_ hj).trans hle
  intro z hz
  obtain ⟨h₁,h₂⟩ := hS z hz
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots hne).mpr
  refine detected (natDegree_map_le.trans (hf.shear_bound s).mono_degree)
    (natDegree_map_le.trans (hg.shear_bound s).mono_degree) hm (y:=z.2) ?_ ?_
  · rw [shear_eval,project,sub_add_cancel]
    exact h₁
  rw [shear_eval,project,sub_add_cancel]
  exact h₂

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact

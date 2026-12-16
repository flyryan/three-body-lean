module

public import ThreeBody.SpatialTurningProjection

/-! # How many first coordinates can a simultaneous solution have? -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {f g : ℝ[X][X]} {a b m n d : ℕ} {x y : ℝ}

/-- Evaluate the first variable, leaving a polynomial in the second. -/
def atParam (f : ℝ[X][X]) (x : ℝ) := f.map (evalRingHom x)

lemma resultant_at (f g : ℝ[X][X]) (m n : ℕ) (x : ℝ) :
    (resultant f g m n).eval x = resultant (atParam f x) (atParam g x) m n :=
  (resultant_map_map f g m n (evalRingHom x)).symm

lemma detected (hf : (atParam f x).natDegree ≤ m) (hg : (atParam g x).natDegree ≤ n)
    (hm : m ≠ 0) (hu : (atParam f x).eval y = 0) (hv : (atParam g x).eval y = 0) :
    (resultant f g m n).eval x = 0 := by
  obtain ⟨p,q,_,_,hz⟩ := exists_mul_add_mul_eq_C_resultant _ _ hf hg (Or.inl hm)
  rw [resultant_at]
  simpa [hu,hv] using (congrArg (eval y) hz).symm

lemma active (hf : (atParam f x).natDegree = m) (hg : (atParam g x).natDegree = n)
    (h : IsCoprime (atParam f x) (atParam g x)) : resultant f g m n ≠ 0 := by
  have he : (resultant f g m n).eval x ≠ 0 := by
    rw [resultant_at, ←hf, ←hg]
    exact resultant_ne_zero _ _ h
  exact fun hz => he (by rw [hz, eval_zero])

/-- A finite set of at most `d` values contains all parameters passing `P`. -/
def Limits {α : Type*} (P : α → Prop) (d : ℕ) : Prop :=
  ∃ s : Finset α, s.card ≤ d ∧ ∀ x, P x → x ∈ s

lemma Limits.of_roots {P : ℝ → Prop} {p : ℝ[X]} (hp : p ≠ 0) (hd : p.natDegree ≤ d)
    (h : ∀ x, P x → p.eval x = 0) : Limits P d :=
  ⟨p.roots.toFinset,(Multiset.toFinset_card_le _).trans ((card_roots' p).trans hd),
    fun x hx => Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h x hx))⟩

lemma Limits.weaken {α : Type*} {P Q : α → Prop} {c : ℕ} (h : Limits P c) (hd : c ≤ d)
    (hi : ∀ x, Q x → P x) : Limits Q d := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s,hs.trans hd,fun x hx => he _ (hi x hx)⟩

lemma Limits.fold {α β : Type*} [DecidableEq β] {P : α → Prop} {Q : β → Prop} {c : ℕ} (h : Limits P c) (hd : c ≤ d)
    (u : α → β) (hi : ∀ x, Q x → ∃ t, P t ∧ u t = x) : Limits Q d := by
  obtain ⟨s,hs,he⟩ := h
  refine ⟨s.image u, Finset.card_image_le.trans (hs.trans hd),fun x hx => ?_⟩
  obtain ⟨t,ht,he'⟩ := hi x hx
  exact Finset.mem_image.mpr ⟨t,he t ht,he'⟩

lemma shortlist (hf : Grade f a) (hg : Grade g b)
    (hdf : ∀ t, (atParam f t).natDegree = m) (hdg : ∀ t, (atParam g t).natDegree = n)
    (hm : m ≠ 0) (hc : IsCoprime (atParam f 0) (atParam g 0))
    (hd : m*b+n*a-m*n ≤ d) :
    Limits (fun t => ∃ r, (atParam f t).eval r = 0 ∧ (atParam g t).eval r = 0) d := by
  refine Limits.of_roots (active (hdf 0) (hdg 0) hc)
    ((projection_degree hf hg _ _).trans hd) ?_
  rintro t ⟨r,he,hk⟩
  exact detected (hdf t).le (hdg t).le hm he hk

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact

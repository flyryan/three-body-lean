module

public import ThreeBody.SpaceNewtonVerify

/-! # Soundness of a list of finite polynomial witnesses under reinitialization -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

variable {L : Law} {J : Whole} {r δ ε η : ℚ}

open Search
variable {g : Panel} {B₀ B₁ : Box}

def walk (L : Law) : Box → List Panel → Option Box
  | b, [] => some b
  | b, g::gs => if check L b g then walk L (g.after b) gs else none

structure At (b : Box) (D : Set ℝ) (F : ℝ → Triple3) : Prop where
  mem : (b.time:ℝ) ∈ D
  ordinary : Sundman.ordinary (F b.time)
  close : Holds b F

variable {gs : List Panel} {u₀ : ℚ}

theorem At.auxiliary (H : MaximalFlight M Q V D F) (ha : At B₀ D F) :
    Holds B₀ (filled M Q V D F) := by
  have h := inside H ha.mem
  rw [Holds,←h.eq_of_nhds,←h.deriv_eq]
  exact ha.close

theorem at_next (hl : L.Matches M) (H : MaximalFlight M Q V D F)
    (ha : At B₀ D F) (hg : check L B₀ g = true) :
    At (g.after B₀) D F := by
  have ht := ha.auxiliary H
  have he := covers_flight hg hl H ht (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at he
  have hc := verifies hg hl (dynamics H) ht
  have hv : g.Valid L B₀ := of_decide_eq_true hg
  have hm : ((g.after B₀).time:ℝ) ∈ D := by
    simpa only [Panel.after,Rat.cast_add] using he.1
  refine ⟨hm,?_,?_⟩
  · simp only [Panel.after,Rat.cast_add]
    exact he.2.1.ordinary (by exact_mod_cast hv.2.2.1)
  have hi := inside H hm
  rwa [Holds,hi.eq_of_nhds,hi.deriv_eq]

lemma walk_cons (hw : walk L B₀ (g::gs) = some B₁) :
    check L B₀ g = true ∧ walk L (g.after B₀) gs = some B₁ := by
  rw [walk] at hw
  split at hw
  next h => exact ⟨h,hw⟩
  contradiction

theorem walk_ok (hl : L.Matches M) (H : MaximalFlight M Q V D F)
    (ha : At B₀ D F) (hw : walk L B₀ gs = some B₁) : At B₁ D F := by
  induction gs generalizing B₀ with
  | nil =>
    rw [walk,Option.some.injEq] at hw
    exact hw ▸ ha
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := walk_cons hw
    exact ih (at_next hl H ha hg) hs

/-- Adjacent intervals need no orientation convention. -/
lemma split_path {a b c t : ℝ} (ht : t ∈ uIcc a c) :
    t ∈ uIcc a b ∨ t ∈ uIcc b c := by
  rw [mem_uIcc] at ht ⊢
  rw [mem_uIcc]
  rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases le_total t b with h | h
  · exact Or.inl (Or.inl ⟨h₁,h⟩)
  · exact Or.inr (Or.inl ⟨h,h₂⟩)
  · exact Or.inr (Or.inr ⟨h₁,h⟩)
  exact Or.inl (Or.inr ⟨h,h₂⟩)

lemma on_span (ht : t ∈ uIcc (B₀.time:ℝ) ((g.after B₀).time:ℝ)) :
    ∃ x ∈ Icc (0:ℝ) 1, (B₀.time:ℝ) + (g.span:ℝ)*x = t := by
  have he : ((g.after B₀).time:ℝ) = (B₀.time:ℝ)+(g.span:ℝ) := Rat.cast_add _ _
  let f := fun x : ℝ => (B₀.time:ℝ) + (g.span:ℝ)*x
  have hc : Continuous f := by unfold f; fun_prop
  have ht' : t ∈ uIcc (f 0) (f 1) := by simpa only [he,f,mul_zero,add_zero,mul_one] using ht
  simpa only [uIcc_of_le (zero_le_one' ℝ),Set.mem_image,f] using
    intermediate_value_uIcc hc.continuousOn ht'

theorem walk_floor (hl : L.Matches M) (H : MaximalFlight M Q V D F)
    (ha : At B₀ D F) (hw : walk L B₀ gs = some B₁)
    (hi : Apart (F B₀.time) d) (hd : ∀ g ∈ gs, d ≤ (g.gap:ℝ))
    (ht : t ∈ uIcc (B₀.time:ℝ) (B₁.time:ℝ)) : t ∈ D ∧ Apart (F t) d := by
  induction gs generalizing B₀ with
  | nil =>
    rw [walk,Option.some.injEq] at hw
    subst B₀
    rw [uIcc_self,mem_singleton_iff] at ht
    subst t
    exact ⟨ha.mem,hi⟩
  | cons g gs ih =>
    obtain ⟨hc,hs⟩ := walk_cons hw
    have all : ∀ t ∈ uIcc (B₀.time:ℝ) ((g.after B₀).time:ℝ), t ∈ D ∧ Apart (F t) d := by
      intro t ht
      obtain ⟨x,hx,rfl⟩ := on_span ht
      have he := covers_flight hc hl H (ha.auxiliary H) hx
      exact ⟨he.1,he.2.1.weaken (hd g List.mem_cons_self)⟩
    rcases split_path (b := ((g.after B₀).time:ℝ)) ht with hp|hp
    · exact all _ hp
    exact ih (at_next hl H ha hc) hs (all _ right_mem_uIcc).2
      (fun _ h => hd _ (List.mem_cons_of_mem _ h)) hp

end Newton

end ThreeBody.Space

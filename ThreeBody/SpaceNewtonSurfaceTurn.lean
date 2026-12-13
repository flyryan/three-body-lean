module

public import ThreeBody.SpaceNewtonScanProof

/-! # One strict turn between safe gates, including motions with flat derivatives away from the threshold. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

def Regular (f : ℝ → ℝ) (x : ℝ) :=
  f x = 3/5 → ∃ v, HasDerivAt f v x ∧ v ≠ 0

def Clear (F : ℝ → Triple3) (x : ℝ) :=
  ∀ i, (3:ℝ)/5 < distance F i x

structure Clean (F : ℝ → Triple3) (s e : ℝ) (p : Pair) (t : ℝ) : Prop
    extends Pass F s e p t where
  low : Clear F s
  high : Clear F e
  regular : ∀ q, ∀ x ∈ Icc s e, Regular (distance F q) x

/-- Find an interior minimum also when one endpoint ties the witness. -/
lemma minimum_inside (hc : ContinuousOn W (Icc s e)) (hx : x ∈ Ioo s e)
    (ha : W x ≤ W s) (hb : W x ≤ W e) :
    ∃ y ∈ Ioo s e, W y ≤ W x ∧ IsLocalMin W y := by
  have hi := (hx.1.trans hx.2).le
  obtain ⟨y,hy,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hi) hc
  rcases lt_or_eq_of_le (hm (show x ∈ Icc s e from ⟨hx.1.le,hx.2.le⟩)) with h|h
  · have hl : s < y := lt_of_le_of_ne hy.1 (fun he => (h.trans_le ha).ne (by rw [he]))
    have hr : y < e := lt_of_le_of_ne hy.2 (fun he => (h.trans_le hb).ne (by rw [he]))
    exact ⟨y,⟨hl,hr⟩,h.le,hm.isLocalMin (Icc_mem_nhds hl hr)⟩
  have hk : IsMinOn W (Icc s e) x := fun _ h' => h.symm.trans_le (hm h')
  exact ⟨x,hx,le_rfl,hk.isLocalMin (Icc_mem_nhds hx.1 hx.2)⟩

variable (hc : Clean F s e p t)

include hc
lemma Clean.turn (hx : x ∈ Ioo s e) (hd : distance F q x ≤ 3/5)
    (hm : IsLocalMin (distance F q) x) : q = p ∧ x = t := by
  rcases lt_or_eq_of_le hd with h|h
  · exact hc.only x hx q ⟨h,hm⟩
  obtain ⟨v,hv,hn⟩ := hc.regular q x ⟨hx.1.le,hx.2.le⟩ h
  exact (hn (hm.hasDerivAt_eq_zero hv)).elim

lemma Clean.identify (hx : x ∈ Icc s e) (hd : distance F q x ≤ 3/5) : q = p := by
  have hl : s < x := lt_of_le_of_ne hx.1 (fun h => hd.not_gt (by rw [←h]; exact hc.low _))
  have hr : x < e := lt_of_le_of_ne hx.2 (fun h => hd.not_gt (by rw [h]; exact hc.high _))
  obtain ⟨y,hy,hg,hm⟩ := minimum_inside (hc.cont q) ⟨hl,hr⟩
    (hd.trans (hc.left _)) (hd.trans (hc.right _))
  exact (hc.turn hy (hg.trans hd) hm).1

theorem Clean.inward (hl : s ≤ x) (h : x < y) (hr : y ≤ t)
    (hd : distance F p x ≤ 3/5) : distance F p y < distance F p x := by
  by_contra! hf
  have hx : s < x := lt_of_le_of_ne hl (fun e => hd.not_gt (by rw [←e]; exact hc.low _))
  have hy := hr.trans hc.here.2.le
  obtain ⟨v,hv,hg,hm⟩ := minimum_inside ((hc.cont p).mono (Icc_subset_Icc le_rfl hy))
    ⟨hx,h⟩ (hd.trans (hc.left _)) hf
  exact (hv.2.trans_le hr).ne (hc.turn ⟨hv.1,hv.2.trans_le hy⟩ (hg.trans hd) hm).2

theorem Clean.outward (hl : t ≤ x) (h : x < y) (hr : y ≤ e)
    (hd : distance F p y ≤ 3/5) : distance F p x < distance F p y := by
  by_contra! hf
  have hy : y < e := lt_of_le_of_ne hr (fun e => hd.not_gt (by rw [e]; exact hc.high _))
  have hx := hc.here.1.le.trans hl
  obtain ⟨v,hv,hg,hm⟩ := minimum_inside ((hc.cont p).mono (Icc_subset_Icc hx le_rfl))
    ⟨h,hy⟩ hf (hd.trans (hc.right _))
  exact (hl.trans_lt hv.1).ne' (hc.turn ⟨hx.trans_lt hv.1,hv.2⟩ (hg.trans hd) hm).2

end Surface

end Newton

end ThreeBody.Space

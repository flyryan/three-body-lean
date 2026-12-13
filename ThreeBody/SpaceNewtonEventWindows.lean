module

public import ThreeBody.SpaceNewtonEventComponent

/-! # A rational gate between consecutive times prevents any two visits from merging. -/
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

/-- The reports can be applied to any finite number of windows. -/
structure Windows (F : ℝ → Triple3) (s e : ℝ) (ms : List Report)
    (τ : Fin ms.length → ℝ) (a : Fin (ms.length+1) → ℝ) : Prop where
  enumeration : Enumeration F s e ms τ
  first : a 0 = s
  last : a (Fin.last ms.length) = e
  cont : ∀ p, ContinuousOn (distance F p) (Icc s e)
  safe : ∀ j, Safe F (a j)
  boxes : ∀ i, τ i ∈ Ioo (a i.castSucc) (a i.succ)

variable (W₀ : Windows F s z ms τ a)

include W₀
lemma Windows.increasing : StrictMono a :=
  Fin.strictMono_iff_lt_succ.mpr (fun i => (W₀.boxes i).1.trans (W₀.boxes i).2)

lemma Windows.left (i : Fin ms.length) : s ≤ a i.castSucc :=
  W₀.first.symm.trans_le (W₀.increasing.monotone (Fin.zero_le _))

lemma Windows.right (i : Fin ms.length) : a i.succ ≤ z :=
  (W₀.increasing.monotone (Fin.le_last _)).trans_eq W₀.last

lemma Windows.cover (hx : x ∈ CloseTimes F s z) :
    ∃ i : Fin ms.length, x ∈ CloseTimes F (a i.castSucc) (a i.succ) := by
  have step : ∀ j, x < a j →
      ∃ i : Fin ms.length, x ∈ CloseTimes F (a i.castSucc) (a i.succ) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [W₀.first]; exact fun h => (hx.1.1.not_ge h.le).elim
    | succ i ih =>
      intro he
      rcases lt_trichotomy x (a i.castSucc) with h|h|h
      · exact ih h
      · exact (close_unsafe hx (h.symm ▸ W₀.safe i.castSucc)).elim
      exact ⟨i,⟨h,he⟩,hx.2⟩
  exact step (Fin.last _) (hx.1.2.trans_eq W₀.last.symm)

lemma Windows.same_window {i j : Fin ms.length}
    (hi : x ∈ Ioo (a i.castSucc) (a i.succ))
    (hj : x ∈ Ioo (a j.castSucc) (a j.succ)) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((hj.1.trans hi.2).not_ge
      (W₀.increasing.monotone (Fin.succ_le_castSucc_iff.mpr h))).elim
  · exact h
  exact ((hi.1.trans hj.2).not_ge
    (W₀.increasing.monotone (Fin.succ_le_castSucc_iff.mpr h))).elim

theorem Windows.pass (i : Fin ms.length) :
    Pass F (a i.castSucc) (a i.succ) (ms.get i).label (τ i) := by
  have hv := (W₀.enumeration.exact_iff _ _).mpr ⟨i,rfl,rfl⟩
  refine ⟨fun p => (W₀.cont p).mono (Icc_subset_Icc (W₀.left i) (W₀.right i)),
    W₀.safe _,W₀.safe _,W₀.boxes i,hv.2,?_⟩
  intro x hx q hm
  obtain ⟨j,rfl,rfl⟩ := (W₀.enumeration.exact_iff _ _).mp
    ⟨Ioo_subset_Ioo (W₀.left i) (W₀.right i) hx,hm⟩
  rw [W₀.same_window hx (W₀.boxes j)]
  exact ⟨rfl,rfl⟩

end Newton

end ThreeBody.Space

module

public import ThreeBody.SpaceNewtonSurfaceWindows

/-! # A complete physical chronology for all labelled pairs, including the equality set. -/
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

variable {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
  {σ₀ σ₁ : State} {k₀ : Query}

variable {arr dep : Fin ms.length → ℝ}

/-- Readout in physical time. The auxiliary separators and polynomial panels
do not appear in this statement. -/
structure Profile (F : ℝ → Triple3) (s e : ℝ) (ms : List Report)
    (ws : Fin ms.length → Ports) (arr τ dep : Fin ms.length → ℝ) : Prop
    extends Episodes F s e ms τ where
  entries : ∀ i, arr i ∈ Ioo ((ws i).a:ℝ) ((ws i).b:ℝ)
  exits : ∀ i, dep i ∈ Ioo ((ws i).c:ℝ) ((ws i).d:ℝ)
  times : ∀ i, s < arr i ∧ arr i < τ i ∧ τ i < dep i ∧ dep i < e
  apart : ∀ i j, i < j → dep i < arr j
  negative : ∀ i, ∃ v < 0, HasDerivAt (distance F (ms.get i).label) v (arr i)
  positive : ∀ i, ∃ v > 0, HasDerivAt (distance F (ms.get i).label) v (dep i)
  incoming : ∀ i, StrictAntiOn (distance F (ms.get i).label) (Icc (arr i) (τ i))
  outgoing : ∀ i, StrictMonoOn (distance F (ms.get i).label) (Icc (τ i) (dep i))
  component : ∀ i, connectedComponentIn (CloseTimes F s e) (τ i) = Ioo (arr i) (dep i)
  inside : ∀ x ∈ Icc s e, ∀ q, distance F q x < 3/5 ↔
    ∃ i, q = (ms.get i).label ∧ x ∈ Ioo (arr i) (dep i)
  equal : ∀ x ∈ Icc s e, ∀ q, distance F q x = 3/5 ↔
    ∃ i, q = (ms.get i).label ∧ (x = arr i ∨ x = dep i)

lemma Transit.interval {w : Ports} (hh : Transit F s e p t w y z) :
    CloseTimes F s e = Ioo y z := by
  ext x
  constructor
  · rintro ⟨hx,q,hq⟩
    exact ((hh.inside x (Ioo_subset_Icc_self hx) q).mp hq).2
  intro hx
  have hg := Ioo_subset_Ioo hh.before.1.le hh.after.2.le hx
  exact ⟨hg,p,(hh.inside x (Ioo_subset_Icc_self hg) p).mpr ⟨rfl,hx⟩⟩

variable (hw : Windows F s e ms τ a) (hl : ∀ i, Clear F (a i))
  (ht : ∀ i, Transit F (a i.castSucc) (a i.succ) (ms.get i).label (τ i) (ws i)
    (arr i) (dep i))

include hw hl
lemma locate (hx : x ∈ Icc s e) (hd : distance F q x ≤ 3/5) :
    ∃ i : Fin ms.length, x ∈ Ioo (a i.castSucc) (a i.succ) := by
  have hn (j) : x ≠ a j := fun he => (hl j q).not_ge (he ▸ hd)
  have step : ∀ j, x < a j → ∃ i : Fin ms.length, x ∈ Ioo (a i.castSucc) (a i.succ) := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hw.first]; exact fun h => (hx.1.not_gt h).elim
    | succ i ih =>
      intro hu
      rcases lt_or_gt_of_ne (hn i.castSucc) with h|h
      · exact ih h
      exact ⟨i,h,hu⟩
  exact step (Fin.last _) (lt_of_le_of_ne (hx.2.trans_eq hw.last.symm) (hn _))

include ht in
theorem profile : Profile F s e ms ws arr τ dep := by
  refine ⟨hw.episodes,fun i => (ht i).entry,fun i => (ht i).exit,
    fun i => ⟨(hw.left i).trans_lt (ht i).before.1,(ht i).before.2,(ht i).after.1,
      (ht i).after.2.trans_le (hw.right i)⟩,?_,fun i => (ht i).negative,
    fun i => (ht i).positive,fun i => (ht i).incoming,fun i => (ht i).outgoing,?_,?_,?_⟩
  · intro i j hij
    exact (ht i).after.2.trans ((hw.increasing.monotone
      (Fin.succ_le_castSucc_iff.mpr hij)).trans_lt (ht j).before.1)
  · intro i
    exact ((hw.pass i).component (hw.left i) (hw.right i)).trans (ht i).interval
  · intro x hx q
    constructor
    · intro hd
      obtain ⟨i,hh⟩ := locate hw hl hx hd.le
      exact ⟨i,((ht i).inside x (Ioo_subset_Icc_self hh) q).mp hd⟩
    rintro ⟨i,rfl,hx'⟩
    have he := Ioo_subset_Ioo (ht i).before.1.le (ht i).after.2.le hx'
    exact ((ht i).inside _ (Ioo_subset_Icc_self he) _).mpr ⟨rfl,hx'⟩
  intro x hx q
  constructor
  · intro hd
    obtain ⟨i,hh⟩ := locate hw hl hx hd.le
    exact ⟨i,((ht i).equal x (Ioo_subset_Icc_self hh) q).mp hd⟩
  rintro ⟨i,rfl,ha⟩
  have hc : x ∈ Icc (a i.castSucc) (a i.succ) := by
    rcases ha with rfl|rfl
    · exact ⟨(ht i).before.1.le, (ht i).before.2.le.trans (hw.boxes i).2.le⟩
    exact ⟨(hw.boxes i).1.le.trans (ht i).after.1.le,(ht i).after.2.le⟩
  exact ((ht i).equal x hc _).mpr ⟨rfl,ha⟩

end Surface

end Newton

end ThreeBody.Space

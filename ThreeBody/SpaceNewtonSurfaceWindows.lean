module

public import ThreeBody.SpaceNewtonSurfaceFold
public import ThreeBody.SpaceNewtonScanProof

/-! # Combine a sweep with the certified windows for the physical minima. -/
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

structure Swept (F : ℝ → Triple3) (T : ℚ) (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (ws : Fin ms.length → Ports) : Prop where
  answers : ∀ k ∈ prompts ms cuts ws, Query.Holds k F
  ordered : arranged ms cuts ws = true
  regular : ∀ x ∈ Ico (0:ℝ) (T:ℝ), ∀ p, Regular (distance F p) x

theorem sweep {B₀ : Box} (hc : Cells F B₀ gs T) (hz : B₀.time = 0)
    (ha : accept ms cuts ws gs = true) : Swept F T ms cuts ws := by
  unfold accept at ha
  cases hs : gs.foldlM step (start ms cuts ws) with
  | none => simp [hs] at ha
  | some σ =>
    rw [hs] at ha
    change finish ms cuts ws σ = true at ha
    simp only [finish,Bool.and_eq_true,List.isEmpty_iff] at ha
    have hq := fold_ok hc (show (start ms cuts ws).time = B₀.time from hz.symm) hs ha.1
    rw [hz,Rat.cast_zero] at hq
    exact ⟨hq.1,ha.2,hq.2⟩

variable (hr : Swept F T ms cuts ws)
  (hw : Windows F 0 T ms τ (fun i => (cuts i:ℝ)))

include hr
lemma Swept.clear (i : Fin (ms.length+1)) : Clear F (cuts i) :=
  hr.answers ⟨cuts i,none⟩ (List.mem_append_left _
    (List.mem_ofFn.mpr ⟨i,rfl⟩))

lemma Swept.local_answers (i : Fin ms.length) :
    ∀ k ∈ questions (ms.get i).label (ws i), Query.Holds k F := by
  intro k hk
  exact hr.answers k (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hk⟩))

include hw
lemma Swept.points (i : Fin ms.length) :
    Points F (cuts i.castSucc) (cuts i.succ) (ms.get i).label (τ i) (ws i) := by
  obtain ⟨ha,hab,hb,hc,hcd,hd⟩ := arranged_ok hr.ordered i
  have hτ := (hw.enumeration.bounds i).1
  have hl := hr.local_answers i
  simp only [questions,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,
    and_true] at hl
  exact ⟨(Rat.cast_le (K := ℝ)).mpr ha,hab,
    ((Rat.cast_le (K := ℝ)).mpr hb).trans hτ.1.le,
    hτ.2.le.trans ((Rat.cast_le (K := ℝ)).mpr hc),hcd,(Rat.cast_le (K := ℝ)).mpr hd,
    hl.1,hl.2.1,hl.2.2.1,hl.2.2.2⟩

lemma Swept.clean (i : Fin ms.length) :
    Clean F (cuts i.castSucc) (cuts i.succ) (ms.get i).label (τ i) := by
  refine ⟨hw.pass i,hr.clear _,hr.clear _,?_⟩
  intro q x hx
  rcases lt_or_eq_of_le hx.2 with h|h
  · exact hr.regular x ⟨(hw.left i).trans hx.1,h.trans_le (hw.right i)⟩ q
  rw [h]
  exact (hr.clear _).regular q

theorem Swept.times :
    ∃ a b : Fin ms.length → ℝ, ∀ i, Transit F (cuts i.castSucc) (cuts i.succ)
      (ms.get i).label (τ i) (ws i) (a i) (b i) := by
  choose a b he using fun i => (hr.clean hw i).transit (hr.points hw i)
  exact ⟨a,b,he⟩

end Surface

end Newton

end ThreeBody.Space

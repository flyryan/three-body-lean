module

public import ThreeBody.SpaceNewtonEventPanel

/-! # An exhaustive panel scan for an arbitrary list of rational enclosures. -/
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

/-- Require one reported pass per nonempty panel, in time order.
The polynomial trajectory itself is checked separately by `verify`. -/
def count : Box → List Panel → List Report → Bool
  | _, [], xs => xs.isEmpty
  | b, g::gs, xs =>
    if 0 < g.span then
      if noVisit g then count (g.after b) gs xs
      else match xs with
        | [] => false
        | m::ms => single b g m && count (g.after b) gs ms
    else false

/-- Completeness uses a half-open time domain for concatenation.
The individual enclosures are strictly interior and disjoint. -/
structure Census (F : ℝ → Triple3) (s e : ℝ) (ms : List Report) : Prop where
  order : s ≤ e
  all : ∀ m ∈ ms, s < m.left ∧ (m.right:ℝ) < e ∧ m.Accurate F
  sorted : ms.Pairwise (fun a b => (a.right:ℝ) < b.left)
  complete : ∀ t ∈ Ico s e, ∀ i, Visit F i t → ∃ m ∈ ms, m.label = i ∧ m.Contains F t

lemma Census.empty : Census F t t [] :=
  ⟨le_rfl,by simp,by simp,by simp⟩

lemma Census.skip (hh : s < t) (hc : Census F t z ms)
    (hn : ∀ x ∈ Icc s t, ∀ i, ¬Visit F i x) : Census F s z ms := by
  refine ⟨hh.le.trans hc.order,fun a ha =>
    ⟨hh.trans (hc.all a ha).1,(hc.all a ha).2⟩,hc.sorted,?_⟩
  intro x hx i hv
  rcases le_total x t with hw|hw
  · exact (hn x ⟨hx.1,hw⟩ i hv).elim
  exact hc.complete x ⟨hw,hx.2⟩ i hv

lemma Census.prepend (hh : s < t) (hc : Census F t z ms) (hi : Isolated F m s t)
    (hn : ∀ x ∈ Icc s t, ∀ i, Visit F i x → m.label = i ∧ m.Contains F x) :
    Census F s z (m::ms) := by
  refine ⟨hh.le.trans hc.order,?_,List.pairwise_cons.mpr ⟨?_,hc.sorted⟩,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨hi.left,hi.right.trans_le hc.order,hi.accurate⟩
    exact ⟨hh.trans (hc.all a ha).1,(hc.all a ha).2⟩
  · intro a ha
    exact hi.right.trans (hc.all a ha).1
  intro x hx i hv
  rcases le_total x t with hw|hw
  · exact ⟨m,List.mem_cons_self,hn x ⟨hx.1,hw⟩ i hv⟩
  obtain ⟨a,ha,h⟩ := hc.complete x ⟨hw,hx.2⟩ i hv
  exact ⟨a,List.mem_cons_of_mem _ ha,h⟩

theorem count_ok (hl : L.Matches M) (H : MaximalFlight M Q V D F)
    (ha : At B₀ D F) (hw : walk L B₀ gs = some B₁)
    (hc : count B₀ gs ms = true) : Census F B₀.time B₁.time ms := by
  induction gs generalizing B₀ ms with
  | nil =>
    simp only [walk,Option.some.injEq] at hw
    subst B₁
    have hm : ms = [] := by simpa [count] using hc
    subst ms
    exact Census.empty
  | cons g gs ih =>
    obtain ⟨hg,hw⟩ := walk_cons hw
    have ha' := at_next hl H ha hg
    rw [count.eq_def] at hc
    dsimp only at hc
    by_cases hh : 0 < g.span
    · rw [ite_eq_left hh] at hc
      by_cases hn : noVisit g = true
      · rw [ite_eq_left hn] at hc
        exact Census.skip (panel_lt _ hh) (ih ha' hw hc)
          (fun _ ht i => noVisit_ok hg hl H ha hh hn ht i)
      rw [ite_eq_right hn] at hc
      cases ms with
      | nil => contradiction
      | cons m ms =>
        change (single B₀ g m && count (g.after B₀) gs ms) = true at hc
        obtain ⟨hf,hc⟩ := (Bool.and_eq_true _ _).mp hc
        obtain ⟨hi,honly⟩ := single_ok hg hl H ha hh hf
        exact Census.prepend (panel_lt _ hh) (ih ha' hw hc) hi honly
    simp [hh] at hc

end Newton

end ThreeBody.Space

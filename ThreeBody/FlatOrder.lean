module

public import ThreeBody.DiskBoundary

/-! # The middle label is preserved up to the limiting arrival -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

/-- The number is the body in the middle of a lineup. -/
inductive Middle | one | two | three

def between (j : Middle) (s : Triple) : Prop :=
  match j with
  | .one => s.1+s.2.2 = s.2.1
  | .two => s.1+s.2.1 = s.2.2
  | .three => s.2.1+s.2.2 = s.1

def margin (j : Middle) (s : Triple) :=
  match j with
  | .one => s.2.1 - max s.1 s.2.2
  | .two => s.2.2 - max s.1 s.2.1
  | .three => s.1 - max s.2.1 s.2.2

lemma margin_cont (j : Middle) : Continuous (margin j) := by
  cases j <;> unfold margin <;> fun_prop

lemma sign_margin (j : Middle) (hs : Hill.positive s) (hl : OnLine s) :
    (0 < margin j s ↔ between j s) ∧ margin j s ≠ 0 := by
  rcases hs with ⟨ha,hb,hc⟩
  cases j <;> simp only [margin,between,sub_pos,ne_eq,sub_eq_zero,max_def] <;>
    unfold OnLine at hl <;> split <;> grind

lemma middle_unique {i j : Middle} (hp : Hill.positive s)
    (hi : between i s) (hj : between j s) : i = j := by
  obtain ⟨_,_,_⟩ := hp
  cases i <;> cases j <;> simp only [between] at hi hj <;> first | rfl | exfalso; linarith

lemma same_middle {u : ℝ → State E} (ht : 0 < T) (hw : FlowPiece (field M) regular T u)
    (hl : ∀ t ∈ Icc 0 T, lineup (u t).1) (j : Middle) :
    between j (distances (u 0).1) ↔ between j (distances (u T).1) := by
  let f (t : ℝ) := margin j (distances (u t).1)
  have hc : ContinuousOn f (Icc 0 T) :=
    fun t h => ((margin_cont j).continuousAt.comp
      (distances_cont.continuousAt.comp (hw t h).2.continuousAt.fst)).continuousWithinAt
  have h (t) (hr : t ∈ Icc 0 T) : (0 < f t ↔ between j (distances (u t).1)) ∧ f t ≠ 0 :=
    sign_margin j ((ordinary_iff _).mp (hw t hr).1) (line_distances (hl t hr))
  rw [← (h 0 (left_mem_Icc.mpr ht.le)).1,← (h T (right_mem_Icc.mpr ht.le)).1]
  constructor
  · intro h0
    by_contra! hn
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc' ht.le hc (show 0 ∈ Icc (f T) (f 0) from ⟨hn,h0.le⟩)
    exact (h v hv).2 he
  intro hT
  by_contra! hn
  obtain ⟨v,hv,he⟩ := intermediate_value_Icc ht.le hc (show 0 ∈ Icc (f 0) (f T) from ⟨hn,hT.le⟩)
  exact (h v hv).2 he

theorem order_kept [ProperSpace E] {A : Axes E} (hh : 0 < h) (x : graph A M h)
    (hl : lineup (A.render (source x))) (j : Middle) :
    between j (source x) ↔ between j (finish x) := by
  have hh' : source x ∉ releases E M h := by rw [triangle_iff hh x,← line_iff];exact hl
  obtain ⟨hx,⟨D⟩⟩ := realized_limit (s := source x) (T := duration x) (u := finish x) hh x.property
  obtain ⟨u,h0,he,hw,hf⟩ := D.flat_fall hl (added_ordinary hh x hh').1
  have hm := same_middle D.positive hw hf j
  simpa only [h0,hx,he] using hm

end Edge

end ThreeBody.Release

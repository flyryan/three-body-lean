module

public import Alignment.Launch

/-! # An open set of reversals above a mass-independent height -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Release
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane xy)

def tent (a h : ℝ) : Bodies Plane := (xy 0 h,xy (-a) 0,xy a 0)

def Upset (M : Masses) (X : Bodies E) :=
  d23 X < d13 X ∧ d13 X < d12 X ∧ Lands M X

omit [InnerProductSpace ℝ E] in
lemma short_near (h : d23 Q < d13 Q) : ∀ᶠ X in 𝓝 Q, d23 X < d13 X := by
  have hd : Continuous (d23 (E := E)) := by unfold d23;fun_prop
  have he : Continuous (d13 (E := E)) := by unfold d13;fun_prop
  exact hd.continuousAt.eventually_lt he.continuousAt h

/-- Moving the apex slightly toward the heavier body makes side 1–2
longest initially. At the first lineup, body 2 is in the middle. -/
theorem Planar.upset_near {Q : Bodies Plane} (hq : triangle Q) (he : gap Q = 0)
    (hg : d23 Q < d12 Q) (h₁ : M.m₁ ≤ M.m₃) (hm : M.m₂ < M.m₃) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift Q (-u)), Upset M X := by
  have h := Planar.neighborhood hq he hg h₁ hm
  have hb : d23 Q < d13 Q := hg.trans_eq (sub_eq_zero.mp he)
  have hw : Tendsto (fun u : ℝ => shift Q (-u)) (𝓝[>] 0) (𝓝 Q) := by
    simpa only [neg_one_mul] using shift_tendsto Q (-1)
  have hd : 0 < d23 Q := pow_pos (Sundman.ordinary_triangle M hq).2.1 _
  filter_upwards [hw.eventually ((short_near hb).and h).eventually_nhds,self_mem_nhdsWithin]
    with u hu hp
  have hh : 0 < gap (shift Q (-u)) := by
    rw [gap_shift,he]
    linarith only [mul_pos (show 0 < u from hp) hd]
  filter_upwards [hu,gap_cont.continuousAt.eventually (lt_mem_nhds hh)] with X hx hX
  exact ⟨hx.1,sub_pos.mp hX,hx.2⟩

lemma tent_lengths (h : ℝ) :
    d12 (tent 1 h) = 1+h^2 ∧ d23 (tent 1 h) = 4 ∧ d13 (tent 1 h) = 1+h^2 := by
  simp only [d12,d23,d13,tent,xy,← real_inner_self_eq_norm_sq,PiLp.inner_apply,
    Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

/-- The mass restriction fixes the direction of the change in order.
The height threshold is the same for every such mass triple. -/
theorem short_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 3 < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  have hq : triangle (tent 1 h) := by
    simp only [triangle,Variational.independent,leftGap,rightGap,tent,xy,
      ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
    norm_num
    nlinarith
  obtain ⟨ha,hd,hc⟩ := tent_lengths h
  exact Planar.upset_near hq (sub_eq_zero.mpr (ha.trans hc.symm)) (by rw [hd,ha];linarith) h₁ h₂

theorem tall_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 1+2*M.m₃/M.m₁ < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  apply short_tent h₁ h₂ hp
  have hh : 2 ≤ 2 * M.m₃ / M.m₁ :=
    (le_div_iff₀ M.h₁).mpr (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  linarith

theorem open_upsets (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) :
    ∃ X : Bodies Plane, ∀ᶠ Y in 𝓝 X, Upset M Y := by
  obtain ⟨u,hu⟩ := (short_tent h₁ h₂ (h := 2) (by norm_num) (by norm_num)).exists
  exact ⟨_,hu⟩

/-! ## Removing the choice of labels -/
open Planar

lemma SameOrder.rotate {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

lemma SameOrder.swap {X Y : Bodies Plane} (h : SameOrder X Y) :
    SameOrder (Relabel.flip X) (Relabel.flip Y) := by
  obtain ⟨ha,hb,hc⟩ := flip_sides X
  obtain ⟨hd,he,hf⟩ := flip_sides Y
  rw [SameOrder,gap,gap,ha,hb,hc,hd,he,hf]
  have rev {a b c d : ℝ} (hp : 0 < (a-b)*(c-d)) : 0 < (b-a)*(d-c) := by
    rw [← neg_sub a,← neg_sub c,neg_mul_neg]
    exact hp
  exact ⟨rev h.1,rev h.2.2,rev h.2.1⟩

namespace Planar
variable {Q : Bodies Plane}

lemma of_cycle (h : ordered (Relabel.next M) (Relabel.cycle Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.cycle.cycle,fun t ht => (h t ht).rotate.rotate⟩

lemma of_flip (h : ordered (Relabel.reverse M) (Relabel.flip Q)) : ordered M Q := by
  obtain ⟨T,q,v,hq,H,h⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.reverse,fun t ht => (h t ht).swap⟩

/-- With a shortest side fixed, the two possible orders of the
remaining sides differ by swapping its endpoints. -/
theorem equal_shortest (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (hc : d23 Q < d13 Q)
    (h : d12 Q ≠ d13 Q) : ordered M Q := by
  rcases h.lt_or_gt with ha|ha
  · exact launch M hq ⟨(hm.1.trans hm.2).le,hm.2.le⟩ ⟨A_pos.mpr ha,B_pos.mpr hb⟩
  apply of_flip
  apply launch _ (Relabel.flip_rank hq) ⟨hm.1.le,hm.2.ge⟩
  rw [sorted,A_pos,B_pos,(flip_sides Q).1,(flip_sides Q).2.1,(flip_sides Q).2.2]
  exact ⟨ha,hc⟩

/-- Cycle the labels to make side 23 shortest. -/
theorem equal_through (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) : ordered M Q := by
  have rotate {a b c : ℝ} (e : a = b ∧ b = c) : b = c ∧ c = a :=
    ⟨e.2,(e.1.trans e.2).symm⟩
  obtain ⟨ha,hb,hc⟩ := cycle_sides Q
  rcases h.1.lt_or_gt with h₀|h₀
  · rcases h.2.1.lt_or_gt with h₁₂|h₁₂
    · apply of_cycle
      apply of_cycle
      obtain ⟨ha',hb',hc'⟩ := cycle_sides (Relabel.cycle Q)
      apply equal_shortest (M := Relabel.next (Relabel.next M)) (rotate (rotate hm))
        (Relabel.cycle_rank (Relabel.cycle_rank hq)) _ _ (cycle_scalene (cycle_scalene h)).1
      · rwa [hb',hc,ha',hb]
      · rwa [hb',hc,hc',ha]
    exact equal_shortest hm hq h₁₂ (h₁₂.trans h₀) h.1
  rcases h.2.2.lt_or_gt with h₁₃|h₁₃
  · apply of_cycle
    apply equal_shortest (M := Relabel.next M) (rotate hm) (Relabel.cycle_rank hq)
      _ _ (cycle_scalene h).1
    · rwa [hb,ha]
    · rwa [hb,hc]
  exact equal_shortest hm hq (h₁₃.trans h₀) h₁₃ h.1

end Planar

/-! ## The two equivalences -/

def SameLongest (X Y : Bodies E) :=
  (d23 X < d12 X → d13 X < d12 X → d23 Y < d12 Y ∧ d13 Y < d12 Y) ∧
  (d13 X < d23 X → d12 X < d23 X → d13 Y < d23 Y ∧ d12 Y < d23 Y) ∧
  (d12 X < d13 X → d23 X < d13 X → d12 Y < d13 Y ∧ d23 Y < d13 Y)

omit [InnerProductSpace ℝ E] in
lemma SameLongest.cycle {X Y : Bodies E} (h : SameLongest X Y) :
    SameLongest (Relabel.cycle X) (Relabel.cycle Y) := by
  obtain ⟨ha,hb,hc⟩ := cycle_sides X
  obtain ⟨hd,he,hf⟩ := cycle_sides Y
  rw [SameLongest,ha,hb,hc,hd,he,hf]
  exact ⟨h.2.1,h.2.2,h.1⟩

omit [InnerProductSpace ℝ E] in
theorem SameOrder.longest {X Y : Bodies E} (h : SameOrder X Y) : SameLongest X Y := by
  obtain ⟨ha,hb,hc⟩ := h
  unfold gap at ha
  have hp {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : b < a) : d < c :=
    sub_pos.mp (pos_of_mul_pos_right hh (sub_pos.mpr hs).le)
  have hn {a b c d : ℝ} (hh : 0 < (a-b)*(c-d)) (hs : a < b) : c < d :=
    sub_neg.mp (neg_of_mul_pos_right hh (sub_neg.mpr hs).le)
  exact ⟨fun hx hy => ⟨hn hb hx,hp ha hy⟩,fun hx hy => ⟨hn hc hx,hp hb hy⟩,
    fun hx hy => ⟨hn ha hx,hp hc hy⟩⟩

/-- This tests only drops that actually reach a collision-free first lineup. -/
def KeepsLongest (M : Masses) := ∀ (T : ℝ) (q v : ℝ → Bodies Plane),
  FirstLine M T q v → scalene (q 0) → SameLongest (q 0) (q T)

def FullOrder (M : Masses) := ∀ X : Bodies Plane, triangle X → scalene X →
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

lemma FullOrder.keeps (h : FullOrder M) : KeepsLongest M := by
  intro T q v H hs
  obtain ⟨r,p,w,hp,G,hu⟩ := h (q 0) (H.rank 0 (left_mem_Ico.mpr H.time)) hs
  obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
  have ht := right_mem_Icc.mpr H.time.le
  rw [show q T = p T from hq ht]
  exact (hu T ht).longest

theorem KeepsLongest.cycle (h : KeepsLongest M) : KeepsLongest (Relabel.next M) := by
  intro T q v H hs
  exact (h T _ _ H.cycle.cycle (cycle_scalene (cycle_scalene hs))).cycle

theorem Upset.disproves {X : Bodies Plane} (h : Upset M X) : ¬KeepsLongest M := by
  obtain ⟨hb,hc,T,q,v,hq,H,_,he,_⟩ := h
  subst X
  intro h
  have hs : scalene (q 0) := ⟨hc.ne', (hb.trans hc).ne', hb.ne'⟩
  exact he.not_gt ((h _ _ _ H hs).1 (hb.trans hc) hc).2

lemma KeepsLongest.constraint (h : KeepsLongest M) (hm : M.m₁ ≤ M.m₃) : M.m₃ ≤ M.m₂ := by
  by_contra! hn
  obtain ⟨X,hX⟩ := open_upsets hm hn
  exact hX.self_of_nhds.disproves h

theorem keeps_longest_iff (M : Masses) :
    KeepsLongest M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    have ha : M.m₁ ≤ M.m₃ → M.m₃ ≤ M.m₂ := h.constraint
    have hb : M.m₂ ≤ M.m₁ → M.m₁ ≤ M.m₃ := h.cycle.constraint
    have hc : M.m₃ ≤ M.m₂ → M.m₂ ≤ M.m₁ := h.cycle.cycle.constraint
    -- At least one weak comparison holds. Each implies the next around the cycle.
    grind
  exact fun hm => FullOrder.keeps fun _ hq hs => equal_through hm hq hs

theorem full_order_iff (M : Masses) : FullOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ :=
  ⟨fun h => (keeps_longest_iff M).mp h.keeps, fun hm _ hq hs => equal_through hm hq hs⟩

end ThreeBody.Release

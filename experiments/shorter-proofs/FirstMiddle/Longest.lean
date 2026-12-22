module

public import FirstMiddle.Comparison
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.VecNotation

/-! # Exactly when the longest side predicts the first middle body

Unequal masses admit an open set of counterexamples. For equal masses all
three strict comparisons persist from release through the first alignment.
-/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Scalene
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def xy (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
end ThreeBody.Scalene

namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

open Scalene (Plane xy)

def tent (a h : ℝ) : Bodies Plane := (xy 0 h,xy (-a) 0,xy a 0)

theorem tent_geometry (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    triangle (tent a h) ∧ gap (tent a h) = 0 ∧ base (tent a h) = 3*a^2-h^2 := by
  simp only [triangle,Variational.independent,leftGap,rightGap,gap,base,d12,d23,d13,tent,xy,
    ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  constructor
  · nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hh)]
  ring

def Upset (M : Masses) (X : Bodies E) :=
  d23 X < d13 X ∧ d13 X < d12 X ∧ Lands M X

omit [InnerProductSpace ℝ E] in
lemma short_near (h : d23 Q < d13 Q) : ∀ᶠ X in 𝓝 Q, d23 X < d13 X := by
  have hd : Continuous (d23 (E := E)) := by unfold d23;fun_prop
  have he : Continuous (d13 (E := E)) := by unfold d13;fun_prop
  exact hd.continuousAt.eventually_lt he.continuousAt h

/-- Moving the apex slightly toward the heavier body makes side 1–2
longest initially. At the first lineup, body 2 is in the middle. -/
theorem upset_near [ProperSpace E] (hq : triangle Q) (he : gap Q = 0)
    (hg : Guard M Q) (hm : M.m₂ < M.m₃) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift Q (-u)), Upset M X := by
  have h := tall_neighborhood hq he hg hm
  have hb : d23 Q < d13 Q := hg.short_base.trans_eq (sub_eq_zero.mp he)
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

theorem tall_tent {h : ℝ} (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃)
    (hp : 0 < h) (hb : 1+2*M.m₃/M.m₁ < h^2) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ᶠ X in 𝓝 (shift (tent 1 h) (-u)), Upset M X := by
  obtain ⟨hq,he,_⟩ := tent_geometry 1 h one_pos hp
  apply upset_near hq he _ h₂
  obtain ⟨ha,hd,hc⟩ := tent_lengths h
  refine ⟨h₁,h₂.le,?_⟩
  rw [ha,hd,hc]
  have hw := (div_lt_iff₀ M.h₁).mp (lt_sub_iff_add_lt'.mpr hb)
  linarith only [hw]

theorem open_upsets (h₁ : M.m₁ ≤ M.m₃) (h₂ : M.m₂ < M.m₃) :
    ∃ X : Bodies Plane, ∀ᶠ Y in 𝓝 X, Upset M Y := by
  let h := 4+2*M.m₃/M.m₁
  have hp : 0 < h := add_pos (by norm_num) (div_pos (mul_pos (by norm_num) M.h₃) M.h₁)
  have hh := tall_tent h₁ h₂ (sqrt_pos.mpr hp) (by rw [sq_sqrt hp.le];unfold h;linarith)
  obtain ⟨u,hu⟩ := hh.exists
  exact ⟨_,hu⟩

/-! ## The equal-mass case -/

def Arrives (M : Masses) (X : Bodies E) := ∃ T q v, q 0 = X ∧ FirstLine M T q v

lemma Lands.arrives (h : Lands M Q) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H,_⟩ := h
  exact ⟨T,q,v,hq,H⟩

lemma of_cycle (h : Arrives (Relabel.next M) (Relabel.cycle Q)) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.cycle.cycle⟩

lemma of_flip (h : Arrives (Relabel.reverse M) (Relabel.flip Q)) : Arrives M Q := by
  obtain ⟨T,q,v,hq,H⟩ := h
  exact ⟨T,_,_,by rw [hq];rfl,H.reverse⟩

theorem equal_sorted [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (ha : d12 Q < d13 Q) : Lands M Q := by
  have hw := hm.1.trans hm.2
  apply guarded_release hq _ (sub_neg.mpr ha)
  refine ⟨hw.le,hm.2.le,?_⟩
  rw [hw,sub_self,zero_mul]
  exact mul_pos (add_pos M.h₃ M.h₃) (sub_pos.mpr hb)

theorem equal_shortest [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (hb : d23 Q < d12 Q) (hc : d23 Q < d13 Q)
    (h : d12 Q ≠ d13 Q) : Arrives M Q := by
  rcases h.lt_or_gt with ha|ha
  · exact (equal_sorted hm hq hb ha).arrives
  apply of_flip
  have hh : d23 (Relabel.flip Q) < d12 (Relabel.flip Q) := by
    rw [(flip_sides Q).1,(flip_sides Q).2.1]
    exact hc
  exact (equal_sorted (M := Relabel.reverse M) ⟨hm.1.trans hm.2,hm.2.symm⟩
    (Relabel.flip_rank hq) hh ha).arrives

theorem equal_arrives [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) : Arrives M Q := by
  have h₁ : (Relabel.next M).m₁ = (Relabel.next M).m₂ ∧
      (Relabel.next M).m₂ = (Relabel.next M).m₃ := ⟨hm.2,(hm.1.trans hm.2).symm⟩
  have h₂ : (Relabel.next (Relabel.next M)).m₁ = (Relabel.next (Relabel.next M)).m₂ ∧
      (Relabel.next (Relabel.next M)).m₂ = (Relabel.next (Relabel.next M)).m₃ :=
    ⟨(hm.1.trans hm.2).symm,hm.1⟩
  obtain ⟨ha,hb,hc⟩ := cycle_sides Q
  obtain ⟨ha',hb',hc'⟩ := cycle_sides (Relabel.cycle Q)
  rcases h.1.lt_or_gt with h₀|h₀
  · rcases h.2.1.lt_or_gt with h₁₂|h₁₂
    · apply of_cycle
      apply of_cycle
      apply equal_shortest h₂ (Relabel.cycle_rank (Relabel.cycle_rank hq)) _ _
        (cycle_scalene (cycle_scalene h)).1
      · rwa [hb',hc,ha',hb]
      · rwa [hb',hc,hc',ha]
    exact equal_shortest hm hq h₁₂ (h₁₂.trans h₀) h.1
  rcases h.2.2.lt_or_gt with h₁₃|h₁₃
  · apply of_cycle
    apply equal_shortest h₁ (Relabel.cycle_rank hq) _ _ (cycle_scalene h).1
    · rwa [hb,ha]
    · rwa [hb,hc]
  exact equal_shortest hm hq (h₁₃.trans h₀) h₁₃ h.1

/-- The entire segment, including the first alignment, has the initial strict ordering. -/
theorem equal_through [ProperSpace E] (hm : M.m₁ = M.m₂ ∧ M.m₂ = M.m₃)
    (hq : triangle Q) (h : scalene Q) :
    ∃ T q v, q 0 = Q ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder Q (q t) := by
  obtain ⟨T,q,v,h₀,H⟩ := equal_arrives hm hq h
  subst Q
  exact ⟨T,q,v,rfl,H,fun _ ht => H.order_through hm h ht⟩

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
  exact fun hm _ _ _ H hs => (H.order_end hm hs).longest

def FullOrder (M : Masses) := ∀ X : Bodies Plane, triangle X → scalene X →
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ ∀ t ∈ Icc 0 T, SameOrder X (q t)

theorem full_order_iff (M : Masses) : FullOrder M ↔ M.m₁ = M.m₂ ∧ M.m₂ = M.m₃ := by
  constructor
  · intro h
    apply (keeps_longest_iff M).mp
    intro T q v H hs
    obtain ⟨r,p,w,hp,G,hu⟩ := h (q 0) (H.rank 0 (left_mem_Ico.mpr H.time)) hs
    obtain ⟨rfl,hq,_⟩ := H.unique G hp.symm
    have ht := right_mem_Icc.mpr H.time.le
    rw [show q T = p T from hq ht]
    exact (hu T ht).longest
  exact fun hm _ hq hs => equal_through hm hq hs

end ThreeBody.Release

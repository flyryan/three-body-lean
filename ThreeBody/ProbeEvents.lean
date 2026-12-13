module

public import ThreeBody.ProbeGeometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-! # The set of phases that pass the observations -/
@[expose] public section
noncomputable section
open Set Real MeasureTheory
namespace ThreeBody.Probes

def domain : Set ℝ := Icc (-(1/2)) (15015-1/2)
def band (w : ℝ) (k : ℕ) := Icc ((k:ℝ)-w) (k+w)
def pockets (w : ℝ) := ⋃ k ∈ centers, band w k

lemma mem_band {s w : ℝ} {k : ℕ} : s ∈ band w k ↔ |s-k| ≤ w := by
  rw [band,mem_Icc,abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem band_inside {w : ℝ} (hw : w < 1/2) {k : ℕ} (hk : k < 15015) :
    band w k ⊆ domain := by
  intro s hs
  obtain ⟨hl,hr⟩ := hs
  have ha : (0:ℝ) ≤ k := by positivity
  have hb : (k:ℝ) ≤ 15014 := by exact_mod_cast Nat.le_of_lt_succ hk
  constructor <;> linarith only [ha,hb,hw,hl,hr]

theorem pockets_inside {w : ℝ} (hw : w < 1/2) : pockets w ⊆ domain :=
  iUnion₂_subset fun k hk => band_inside hw (nine.2 k hk)

lemma locate {s : ℝ} (hs : s ∈ domain) (h : offset s < outer) :
    ∃ k : ℕ, k < 15015 ∧ |s-k| ≤ outer := by
  have ho := orders.2.2.1
  have hl := (abs_lt.mp h).1
  have hr := (abs_lt.mp h).2
  obtain ⟨ha,hb⟩ := hs
  have h₁ : (-1:ℝ) < round s := by linarith only [ha,hr,ho]
  have h₂ : (round s : ℝ) < 15015 := by linarith only [hb,hl,ho]
  have hi : (-1:ℤ) < round s := by exact_mod_cast h₁
  have hj : round s < (15015:ℤ) := by exact_mod_cast h₂
  refine ⟨(round s).toNat,by omega,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  exact h.le

/-- Lower and upper tests can use different observed distances. The
distinction also accommodates an entire time neighborhood of each test. -/
structure Reliable (b : ℝ) (A : Set ℝ) : Prop where
  radius : |b - 2*π*σ| ≤ δ
  support : A ⊆ domain
  necessary : ∀ s ∈ A, (∃ d : ℝ, |d - chord s| ≤ δ ∧ d ≤ b) ∧
    ∀ z ∈ forbidden, ∃ d : ℝ, |d - chord (phase turns z.1 z.2 s)| ≤ δ ∧ √σ ≤ d
  sufficient : ∀ s ∈ domain, (∀ d : ℝ, |d - chord s| ≤ δ → d < b) →
    (∀ z ∈ forbidden, ∀ d : ℝ, |d - chord (phase turns z.1 z.2 s)| ≤ δ → √σ < d) → s ∈ A

theorem Reliable.sandwich {b : ℝ} {A : Set ℝ} (H : Reliable b A) :
    pockets inner ⊆ A ∧ A ⊆ pockets outer := by
  constructor
  · intro s hs
    have ha := pockets_inside (orders.2.1.trans orders.2.2.1) hs
    obtain ⟨k,hk,hh⟩ := mem_iUnion₂.mp hs
    have hc := mem_band.mp hh
    apply H.sufficient s ha
    · intro d hd
      apply inner_test hd H.radius
      exact le_trans (round_le s (k:ℤ)) (by simpa using hc)
    exact fun z hz _ hd => later_miss hk hz (hc.trans orders.2.1.le) hd
  intro s hs
  obtain ⟨⟨d,hd,hb⟩,passes⟩ := H.necessary s hs
  have hh : offset s < outer := lt_of_not_ge fun hh => hb.not_gt (outer_test hd H.radius hh)
  obtain ⟨k,hk,h⟩ := locate (H.support hs) hh
  refine mem_iUnion₂.mpr ⟨k,?_,mem_band.mpr h⟩
  by_contra hn
  obtain ⟨z,hz,hit⟩ := later_hit hk hn
  obtain ⟨d',hd',hp⟩ := passes z hz
  exact hp.not_gt (hit s h d' hd')

/-- The discrete observation version. Bounds may be used for either
choice of convention at a ball boundary. -/
theorem readings {b : ℝ} {first : ℝ → ℝ} {later : ℕ × ℕ → ℝ → ℝ}
    (hb : |b - 2*π*σ| ≤ δ)
    (hf : ∀ s ∈ domain, |first s - chord s| ≤ δ)
    (hl : ∀ s ∈ domain, ∀ z ∈ forbidden,
      |later z s - chord (phase turns z.1 z.2 s)| ≤ δ) :
    Reliable b {s | s ∈ domain ∧ first s ≤ b ∧ ∀ z ∈ forbidden, √σ ≤ later z s} := by
  refine ⟨hb,fun _ hs => hs.1,?_,?_⟩
  · rintro s ⟨hs,hf',hl'⟩
    exact ⟨⟨_,hf s hs,hf'⟩,fun z hz => ⟨_,hl s hs z hz,hl' z hz⟩⟩
  exact fun s hs h₁ h₂ => ⟨hs,(h₁ _ (hf s hs)).le,
    fun z hz => (h₂ z hz _ (hl s hs z hz)).le⟩

/-- Exact total length, with disjointness proved before summing. -/
theorem length {w : ℝ} (h₁ : 0 < w) (h₂ : w < 1/2) :
    volume.real (pockets w) = 18*w := by
  have hd : PairwiseDisjoint (↑centers) (band w) := by
    intro i _ j _ hij
    apply disjoint_left.mpr
    rintro x ⟨hl,hr⟩ ⟨ha,hb⟩
    rcases lt_or_gt_of_ne hij with h|h
    · have : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith
    have : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith
  rw [pockets,measureReal_biUnion_finset hd (fun _ _ => measurableSet_Icc)
    (fun _ _ => measure_Icc_lt_top.ne)]
  have hlen (k : ℕ) : volume.real (band w k) = 2*w := by
    rw [band,Real.volume_real_Icc_of_le (by linarith)]
    ring
  simp only [hlen,Finset.sum_const,nine.1,nsmul_eq_mul]
  norm_num
  ring

end ThreeBody.Probes

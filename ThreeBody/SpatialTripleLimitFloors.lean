module

public import ThreeBody.SpatialTripleLimitReserve

/-! # Every complete motion has positive floors, with no total computable selector -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release hiding gap
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

def Floors (G : ℝ) (hg : 0<G) (c : Code) (n : ℕ) : Prop :=
  ∃ D f, Launch G hg c D f ∧ Icc (0:ℝ) 1 ⊆ D ∧
    ∀ t∈Icc (0:ℝ) 1, gap n≤diameter (f t) ∧ gap n≤(masses G hg).spread (f t)

lemma diameter_pos (h : 0<M.spread Q) : 0<diameter Q := by
  by_contra! hn
  rw [diameter,max_le_iff,max_le_iff] at hn
  have ha := norm_le_zero_iff.mp hn.1
  have hb := norm_le_zero_iff.mp hn.2.1
  have hc := norm_le_zero_iff.mp hn.2.2
  simp [Masses.spread,Masses.relative,ha,hb,hc] at h

lemma Floors.reserve {hg : 0<G} (h : Floors G hg c n) : Reserve G hg c n := by
  obtain ⟨D,f,H,_,h⟩ := h
  exact ⟨D,f,H,fun t _ ht _ => .inr (h t (Ioo_subset_Icc_self ht)).2⟩

theorem exists_floors {hg : 0<G} (h : Future G hg c) : ∃ n, Floors G hg c n := by
  obtain ⟨D,f,H,hi⟩ := h
  have hj : Icc (0:ℝ) 1 ⊆ D := Icc_subset_Ici_self.trans hi
  let w (t : ℝ) := min (diameter (f t)) ((masses G hg).spread (f t))
  have hc : ContinuousOn w (Icc 0 1) := by
    have hs : Continuous ((masses G hg).spread (E:=E)) := by
      unfold Masses.spread Masses.relative
      fun_prop
    intro t ht
    have hf := (H.flight.laws _ (hj ht)).cont
    exact ContinuousAt.continuousWithinAt (f:=w)
      ((diameter_cont.continuousAt.comp hf).min (hs.continuousAt.comp hf))
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr zero_le_one) hc
  have he := (H.flight.laws _ (hj ht)).apart
  have hw : 0<w t := lt_min (diameter_pos he) he
  obtain ⟨n,hn⟩ := (Enclosures.gap_zero.eventually (gt_mem_nhds hw)).exists
  exact ⟨n,D,f,H,hj,fun u hu => le_min_iff.mp (hn.le.trans (hm hu))⟩

theorem equivalent (h : Range G) (c : Code) :
    (Future G h.pos c ↔ ∃ n, Floors G h.pos c n) ∧
      (Future G h.pos c ↔ ∃ n, Reserve G h.pos c n) := by
  have hr : (∃ n, Reserve G h.pos c n) → Future G h.pos c := by
    rintro ⟨n,hn⟩
    exact (future_iff h.pos h.high c).mpr
      (Names.positive.mp ((gap_pos _).trans (reserve_forces h hn)).ne')
  have hf : (∃ n, Floors G h.pos c n) → ∃ n, Reserve G h.pos c n :=
    fun ⟨n,hn⟩ => ⟨n,hn.reserve⟩
  exact ⟨⟨exists_floors,hr ∘ hf⟩,⟨hf ∘ exists_floors,hr⟩⟩

theorem no_floors (h : Range G) :
    ¬∃ b : Code → ℕ, Computable b ∧ ∀ c, Future G h.pos c → Floors G h.pos c (b c) := by
  rintro ⟨b,hb,he⟩
  exact no_reserve h ⟨b,hb,fun c hc => (he c hc).reserve⟩

end TripleLimit
end ThreeBody.Space

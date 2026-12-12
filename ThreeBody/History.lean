module

public import ThreeBody.Disk

/-! # Every prescribed first alignment determines a unique normalized shape history -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T S : ℝ} {e u : E}
variable {f g : ℝ → DiskPoint} {s t : ℝ} {z : DiskPoint}

/-- The argument is the fraction of the elapsed physical time from ejection to first alignment.
Outside [0,1] the function takes the nearest endpoint value. -/
def curve (T : ℝ) (P : Path E) (t : ℝ) : DiskPoint :=
  if t ≤ 0 then pole else if t < 1 then P.shape (T*t) else P.shape T

def History (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → DiskPoint) := ∃ T, ∃ P : Path E, FirstHit equal T P ∧ f = curve T P

lemma curve_zero (T : ℝ) (P : Path E) : curve T P 0 = pole := by simp [curve]
lemma curve_one (T : ℝ) (P : Path E) : curve T P 1 = P.shape T := by simp [curve]

lemma curve_at (T : ℝ) (P : Path E) (ht : t ∈ inside) :
    curve T P t = P.shape (T*t) := by simp only [curve,ite_eq_right ht.1.not_ge,ite_eq_left ht.2]

lemma curve_eq (H : FirstHit equal T P) (G : FirstHit equal S Q)
    (he : P.shape T = Q.shape S) : curve T P = curve S Q := by
  funext t
  unfold curve
  split
  · rfl
  rename_i ht
  split
  · rename_i ht'
    have hh := H.meet_end G he (T*t) (scaled_time H.time ⟨not_le.mp ht,ht'⟩)
    rw [show S/T*(T*t) = S*t by have := H.time; field_simp] at hh
    exact hh.symm
  exact he

theorem History.start (H : History E f) : f 0 = pole ∧ Equator (f 1) := by
  obtain ⟨T,P,H,rfl⟩ := H
  rw [curve_zero,curve_one]
  exact ⟨rfl,rim H⟩

lemma History.open_point (H : History E f) (ht : t ∈ inside) :
    Interior (f t) ∧ f t ≠ pole := by
  obtain ⟨T,P,H,rfl⟩ := H
  rw [curve_at T P ht]
  have hu := scaled_time H.time ht
  refine ⟨interior H hu,?_⟩
  intro he
  have hh := shape_identity (H.I_pos hu)
  rw [he,pole] at hh
  norm_num at hh
  linarith only [hh,H.off_pole hu]

lemma History.same_end (H : History E f) (G : History E g) (he : f 1 = g 1) : f = g := by
  obtain ⟨T,P,H,rfl⟩ := H
  obtain ⟨S,Q,G,rfl⟩ := G
  rw [curve_one,curve_one] at he
  exact curve_eq H G he

lemma History.cross (H : History E f) (G : History E g)
    (hs : s ∈ inside) (ht : t ∈ inside) (he : f s = g t) : f = g ∧ s = t := by
  obtain ⟨T,P,H,rfl⟩ := H
  obtain ⟨S,Q,G,rfl⟩ := G
  rw [curve_at T P hs,curve_at S Q ht] at he
  obtain ⟨ha,hb⟩ := H.meet_inside G (scaled_time H.time hs) (scaled_time G.time ht) he
  rw [mul_div_cancel_left₀ _ H.time.ne',mul_div_cancel_left₀ _ G.time.ne'] at ha
  exact ⟨curve_eq H G hb,ha⟩

lemma History.ne_end (H : History E f) (G : History E g) (hs : s ∈ inside) :
    f s ≠ g 1 := by
  intro he
  have hh := (H.open_point hs).1
  rw [he] at hh
  exact hh.ne G.start.2

/-- The common initial pole is excluded. Intersections at the first alignment are included. -/
theorem History.no_crossing (H : History E f) (G : History E g)
    (hs : s ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) (he : f s = g t) :
    f = g ∧ s = t := by
  rcases hs.2.eq_or_lt with a|a <;> rcases ht.2.eq_or_lt with b|b
  · subst s t
    exact ⟨H.same_end G he,rfl⟩
  · subst s
    exact False.elim (G.ne_end H ⟨ht.1,b⟩ he.symm)
  · subst t
    exact False.elim (H.ne_end G ⟨hs.1,a⟩ he)
  exact H.cross G ⟨hs.1,a⟩ ⟨ht.1,b⟩ he

variable [ProperSpace E] (B : BasisPair e u)
include B

theorem unique_alignment (h : Equator z) : ∃! f, History E f ∧ f 1 = z := by
  obtain ⟨T,P,H,hz⟩ := reach_rim B h
  have hh : History E (curve T P) := ⟨T,P,H,rfl⟩
  have he := (curve_one T P).trans hz
  exact ⟨curve T P,⟨hh,he⟩,fun g hg => hg.1.same_end hh (hg.2.trans he.symm)⟩

theorem unique_interior (h : Interior z) (hne : z ≠ pole) :
    ∃! w : (ℝ → DiskPoint) × ℝ, History E w.1 ∧ w.2 ∈ inside ∧ w.1 w.2 = z := by
  obtain ⟨T,P,H,s,hs,hz⟩ := reach_interior B h hne
  have hh : History E (curve T P) := ⟨T,P,H,rfl⟩
  have ht := shorter H.time hs
  have he : curve T P (s/T) = z := by
    rw [curve_at T P ht,mul_div_cancel₀ _ H.time.ne',hz]
  refine ⟨(curve T P,s/T),⟨hh,ht,he⟩,?_⟩
  rintro ⟨f,t⟩ ⟨hf,ht',he'⟩
  obtain ⟨hu,hv⟩ := hf.cross hh ht' ht (he'.trans he.symm)
  exact Prod.ext hu hv

end Shapes

end ThreeBody

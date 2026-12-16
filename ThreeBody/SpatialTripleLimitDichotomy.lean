module

public import ThreeBody.SpatialTripleLimitRep

/-! # Before time one the trajectory either ends at the origin or continues for all future time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

def Launch (G : ℝ) (hg : 0<G) (c : Code) (D : Set ℝ) (f : ℝ → Triple3) :=
  MaximalFlight (masses G hg) here (input c) D f

def Collapse (G : ℝ) (hg : 0<G) (c : Code) : Prop :=
  ∃ D f, Launch G hg c D f ∧ ∃ T ∈ Ioo (0:ℝ) 1, D=Iio T ∧ Tendsto f (𝓝[<] T) (𝓝 0)

def Future (G : ℝ) (hg : 0<G) (c : Code) : Prop :=
  ∃ D f, Launch G hg c D f ∧ Ici 0 ⊆ D

def Reaches (G : ℝ) (hg : 0<G) (c : Code) : Prop :=
  ∃ D f, Launch G hg c D f ∧ 1∈D

variable (hg : 0<G)
variable (hle : G≤9*√2)

lemma exists_launch (c : Code) : ∃ D f, Launch G hg c D f :=
  spatial _ _ _ ordinary

include hle

theorem dichotomy (h : Launch G hg c D f) :
    (¬(eval c 0).Dom → D=Iio (date G) ∧ Tendsto f (𝓝[<] (date G)) (𝓝 0)) ∧
    ((eval c 0).Dom → Ici 0 ⊆ D) := by
  unfold Launch input at h
  constructor
  · intro hh
    rw [Names.zero_iff.mpr hh,radial] at h
    exact ends hg hle h
  exact fun hh => complete hg hle (circle _) (mt horizontal.mp (Names.positive.mpr hh)) h

theorem reach_iff (h : Launch G hg c D f) : 1∈D ↔ (eval c 0).Dom := by
  have hh := dichotomy hg hle h
  refine ⟨fun h₁ => ?_,fun he => hh.2 he (by norm_num)⟩
  by_contra he
  rw [(hh.1 he).1,mem_Iio] at h₁
  exact (bounds hg hle).2.not_ge h₁.le

theorem triple_iff (c : Code) : Collapse G hg c ↔ ¬(eval c 0).Dom := by
  constructor
  · rintro ⟨D,f,H,T,hT,h,_⟩ he
    have ht := (reach_iff hg hle H).mpr he
    rw [h,mem_Iio] at ht
    exact hT.2.not_ge ht.le
  intro hn
  obtain ⟨D,f,H⟩ := exists_launch hg c
  have hb := bounds hg hle
  exact ⟨D,f,H,date G,⟨lt_of_lt_of_le (by norm_num) hb.1,hb.2⟩,(dichotomy hg hle H).1 hn⟩

theorem future_iff (c : Code) : Future G hg c ↔ (eval c 0).Dom := by
  constructor
  · rintro ⟨D,f,H,h⟩
    exact (reach_iff hg hle H).mp (h (by norm_num))
  intro he
  obtain ⟨D,f,H⟩ := exists_launch hg c
  exact ⟨D,f,H,(dichotomy hg hle H).2 he⟩

theorem at_one (c : Code) : Reaches G hg c ↔ (eval c 0).Dom := by
  constructor
  · rintro ⟨D,f,H,h⟩
    exact (reach_iff hg hle H).mp h
  intro he
  obtain ⟨D,f,H⟩ := exists_launch hg c
  exact ⟨D,f,H,(reach_iff hg hle H).mpr he⟩

end TripleLimit
end ThreeBody.Space

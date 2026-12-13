module

public import ThreeBody.Arrival
public import ThreeBody.LineGeometry
public import ThreeBody.DropUnique

/-! # The first regular lineup and its unique Newtonian history -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T r t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

/-- The bodies start at rest. The equations hold throughout the closed
interval, with no collisions. The first zero of area is the endpoint. -/
structure FirstLine (M : Masses) (T : ℝ) (q v : ℝ → Bodies E) : Prop where
  time : 0 < T
  rest : v 0 = 0
  ordinary : ∀ u ∈ Icc 0 T, Sundman.ordinary (q u)
  speed : ∀ u ∈ Icc 0 T, HasDerivAt q (v u) u
  newton : ∀ u ∈ Icc 0 T, HasDerivAt v (M.accel (q u)) u
  rank : ∀ u ∈ Ico 0 T, triangle (q u)
  finish : area (q T,v T) = 0

lemma FirstLine.earlier (H : FirstLine M T q v) (ht : t ∈ Ioo 0 T) : Drop M t q v :=
  ⟨ht.1,H.rest,fun u hu => H.rank u ⟨hu.1,hu.2.trans_lt ht.2⟩,
    fun u hu => H.speed u ⟨hu.1,hu.2.trans ht.2.le⟩,
    fun u hu => H.newton u ⟨hu.1,hu.2.trans ht.2.le⟩⟩

lemma FirstLine.not_triangle (H : FirstLine M T q v) : ¬triangle (q T) :=
  not_lt.mpr H.finish.le

theorem FirstLine.unique {p w : ℝ → Bodies E} (H : FirstLine M T q v)
    (G : FirstLine M r p w) (he : q 0 = p 0) :
    T = r ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  have hs : Icc 0 (min T r) ⊆ Icc 0 T := Icc_subset_Icc le_rfl (min_le_left _ _)
  have ht : Icc 0 (min T r) ⊆ Icc 0 r := Icc_subset_Icc le_rfl (min_le_right _ _)
  have hu := unique_regular (F := field M) (f := phase q v) (g := phase p w)
    (a := 0) (b := min T r)
    (fun t h => (H.speed t (hs h)).prodMk (H.newton t (hs h)))
    (fun t h => (G.speed t (ht h)).prodMk (G.newton t (ht h)))
    (fun t h => field_regular M (H.ordinary t (hs h)))
    (fun t h => field_regular M (G.ordinary t (ht h)))
    (by unfold phase;rw [H.rest,G.rest,he])
  rcases lt_trichotomy T r with h|h|h
  · rw [min_eq_left h.le] at hu
    have he' : q T = p T := congrArg Prod.fst (hu (right_mem_Icc.mpr H.time.le))
    exact (H.not_triangle (he'.symm ▸ G.rank T ⟨H.time.le,h⟩)).elim
  · rw [min_eq_left h.le] at hu
    exact ⟨h,fun _ ha => congrArg Prod.fst (hu ha),fun _ ha => congrArg Prod.snd (hu ha)⟩
  rw [min_eq_right h.le] at hu
  have he' : q r = p r := congrArg Prod.fst (hu (right_mem_Icc.mpr G.time.le))
  exact (G.not_triangle (he' ▸ H.rank r ⟨G.time.le,h⟩)).elim

def Lands (M : Masses) (X : Bodies E) :=
  ∃ T q v, q 0 = X ∧ FirstLine M T q v ∧ Middle (q T) ∧ d12 (q T) < d13 (q T) ∧
    d23 (q T) < d13 (q T)

theorem Drop.terminal [ProperSpace E] (H : Drop M r q v) (hg : Guard M (q 0))
    (hc : Strong M (q r) (v r)) : Lands M (q 0) := by
  obtain ⟨T,z,G⟩ := H.arrives hg hc
  have ht := H.time.trans G.length
  have hz : z 0 = (q 0,v 0) := G.agrees (left_mem_Icc.mpr H.time.le)
  obtain ⟨hb,ha⟩ := H.at_line hg hc G
  exact ⟨T,fun s => (z s).1,fun s => (z s).2,congrArg Prod.fst hz,
    ⟨ht,(congrArg Prod.snd hz).trans H.rest,G.ordinary,
      fun u hu => (G.motion u hu).fst,fun u hu => (G.motion u hu).snd,G.positive,G.finish⟩,
    middle_of_largest (G.ordinary T (right_mem_Icc.mpr ht.le)) G.finish ha (hb.trans ha)⟩

end ThreeBody.Release

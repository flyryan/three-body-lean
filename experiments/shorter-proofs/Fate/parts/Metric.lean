module

public import ThreeBody.SpatialSignalStart

/-! # The seven modes under a change of labels -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}

open BoundedPair (lengthAt)
local notation "rot" => Ejection.Cycle.next

/-- The bounded and returning alternatives use only the forward diameter. -/
private lemma by_span {m : Mode} (h : EqOn (spanAt f) (spanAt g) (Ici 0))
    (d : Distances M f m ↔ Distances N g m) : Fate M f m ↔ Fate N g m := by
  have he : spanAt f =ᶠ[atTop] spanAt g := (eventually_ge_atTop 0).mono fun _ ht => h ht
  have hb : (∃ b : ℝ, ∀ t ≥ 0, spanAt f t ≤ b) ↔ ∃ b : ℝ, ∀ t ≥ 0, spanAt g t ≤ b := by
    refine exists_congr fun b => forall_congr' fun t => forall_congr' fun ht => ?_
    rw [h (mem_Ici.mpr ht)]
  have hl : Limited (spanAt f) ↔ Limited (spanAt g) :=
    exists_congr fun b => eventually_congr (he.mono fun _ ht => by rw [ht])
  rw [Fate,Fate,hb,Inertia.visits_iff,Inertia.visits_iff,hl,tendsto_congr' he,d]

private lemma same_pace (h : lengthAt f =ᶠ[atTop] lengthAt g) (i : Pace) :
    Shows f i ↔ Shows g i := by
  cases i <;> simp only [Shows]
  · exact exists_congr fun _ => eventually_congr (h.mono fun _ ht => by rw [ht])
  · exact and_congr (tendsto_congr' h) (tendsto_congr' (h.mono fun t ht => congrArg (· / t) ht))
  · exact exists_congr fun _ => and_congr_right fun _ =>
      eventually_congr (h.mono fun _ ht => by rw [ht])

/-- A record follows from the three labelled distances alone. -/
theorem record_of_lengths (M : Masses) (h : Sides.History D F f g) :
    Signal.SameRecord M M D F f g := by
  refine ⟨h.1,fun t ht => Sides.size_from_lengths M (h.2 t ht),?_,?_⟩
  · intro t ht
    have ord (P : Triple3) : Sundman.ordinary P ↔ (Sides.distances P).1 ≠ 0 ∧
        (Sides.distances P).2.1 ≠ 0 ∧ (Sides.distances P).2.2 ≠ 0 := by
      simp only [ordinary_edges,Sides.distances,norm_ne_zero_iff]
    rw [ord,ord,h.2 t ht]
  intro _ hd m
  have he : ∀ t ≥ 0, Sides.distances (f t) = Sides.distances (g t) := fun t ht => h.2 _ (hd ht)
  apply by_span
  · intro t ht
    have k := he t ht
    simp only [Sides.distances,Prod.mk.injEq] at k
    rw [spanAt,spanAt,Ejection.diameter,Ejection.diameter,norm_sub_rev (f t).2.2 (f t).1,
      norm_sub_rev (g t).2.2 (g t).1,k.1,k.2.1,k.2.2]
  have eq := (eventually_ge_atTop (0 : ℝ)).mono he
  simp only [Sides.distances,Prod.mk.injEq] at eq
  unfold Distances
  exact exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr (same_pace (f:=f) (g:=g) (eq.mono fun _ b => b.2.1) _)
      (and_congr (same_pace (f:=rot f) (g:=rot g) (eq.mono fun _ b => b.2.2) _)
        (and_congr (same_pace (f:=rot (rot f)) (g:=rot (rot g)) (eq.mono fun _ b => b.1) _) Iff.rfl))


/-- Cycling the names permutes the escape rates together with the masses. -/
private lemma around (M : Masses) (f : ℝ → Triple3) (m : Mode) :
    Fate (masses M) (rot f) m ↔ Fate M f m := by
  apply by_span
  · intro t _
    simp only [spanAt,Ejection.diameter,Ejection.Cycle.next,labels,norm_sub_rev,
      max_comm,max_assoc]
  refine ⟨Distances.unshift,fun h => ?_⟩
  exact (Distances.unshift (M:=masses (masses M)) (f:=rot (rot f)) h).unshift

private lemma back (M : Masses) (f : ℝ → Triple3) (m : Mode) :
    Fate (Relabel.reverse M) (Transpose.swap f) m ↔ Fate M f m := by
  apply by_span
  · intro t _
    simp only [spanAt,Ejection.diameter,Transpose.swap,Relabel.flip,norm_sub_rev,
      max_comm,max_left_comm]
  have change (M : Masses) (f : ℝ → Triple3) (u : Distances M f m) :
      Distances (Relabel.reverse M) (Transpose.swap f) m := by
    obtain ⟨i,j,k,a,b,c,d⟩ := u
    have r : pattern (Relabel.reverse M) i k j = pattern M i j k := by
      cases i <;> cases j <;> cases k <;> rfl
    refine ⟨i,k,j,?_,?_,?_,r.trans d⟩
    · exact (same_pace (f:=Transpose.swap f) (g:=f)
        (Eventually.of_forall fun _ => norm_sub_rev _ _) i).mpr a
    · exact (same_pace (f:=rot (Transpose.swap f)) (g:=rot (rot f))
        (Eventually.of_forall fun _ => norm_sub_rev _ _) k).mpr c
    · exact (same_pace (f:=rot (rot (Transpose.swap f))) (g:=rot f)
        (Eventually.of_forall fun _ => norm_sub_rev _ _) j).mpr b
  exact ⟨change _ _,change M f⟩

lemma Naming.fate (k : Naming) (M : Masses) (f : ℝ → Triple3) (m : Mode) :
    Fate (k.body M) (k.act f) m ↔ Fate M f m := by
  cases k
  · exact Iff.rfl
  · exact around M f m
  · exact (around _ _ _).trans (around M f m)
  · exact back M f m
  · exact (back _ _ _).trans (around M f m)
  · exact (back _ _ _).trans ((around _ _ _).trans (around M f m))


/-- This implication uses no equations of motion. For the conclusion about
the seven fates the mass lists coincide, so the spatial scale is one. -/
theorem SameOrbit.record (h : SameOrbit M N P V Q W D F f g) :
    Signal.SameRecord M N D F f g := by
  have hI := h.size
  obtain ⟨s,B,k,hs,hb,hD,R,x,y,_,_,ht⟩ := h
  refine ⟨hD,hI,?_,?_⟩
  · intro t hu
    rw [← Ejection.Frame.ordinary R.toLinearIsometry (f t),
      ← shift_ordinary (x+t • y),ht t hu,k.ordinary,Scale.regular_iff hs.pos]
  intro same hd m
  subst N
  have hg : M.G=B.G := by rw [←hb]; cases k <;> rfl
  obtain ⟨rfl,rfl⟩ := hs.equal hg
  have eq : Sides.History D F f (k.act g) := by
    refine ⟨hD,fun t hu => ?_⟩
    have hx := ht t hu
    simp only [one_smul] at hx
    rw [Naming.act,←hx]
    simp only [Sides.distances,shiftBy,diag,Prod.fst_add,Prod.snd_add,add_sub_add_right_eq_sub,
      Ejection.Frame.send,←map_sub,LinearIsometry.norm_map]
  have hf := k.fate M g m
  rw [hb] at hf
  exact ((record_of_lengths M eq).outcome rfl hd m).trans hf

end ThreeBody.Space.Tidal.LongRange.Impact

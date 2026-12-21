module

public import LinePairs.Curve

@[expose] public section
namespace LinePairs
noncomputable section
open LineRadial LineVary LineBuild LineGrain LineScale LineMarks Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {p : Params K}

open Polynomial

lemma lift_list {d : Table I K} {c s : ℕ} (v : ∀ r,∃ t : Finset K,
    t.card ≤ s ∧ ∀ w,Accepts d r w → w∈t) (f : Finset K) (h : f.card≤c)
    (a : ∀ r w,Accepts d r w → r∈f) : Bound d (c*s) := by
  classical
  choose t ct rt using v
  let b := fun r=> (t r).image (fun w=>(r,w))
  refine ⟨f.biUnion b,?_,fun r w e=>mem_biUnion.mpr ⟨r,a r w e,
    mem_image.mpr ⟨w,rt r w e,rfl⟩⟩⟩
  exact (card_biUnion_le_card_mul f b s (fun r _=>card_image_le.trans (ct r))).trans
    (Nat.mul_le_mul_right s h)

theorem weaken {d : Table I K} {b c : ℕ} (h : Bound d b) (e : b≤c) : Bound d c := by
  obtain ⟨s,t,u⟩:=h
  exact ⟨s,t.trans e,u⟩

theorem across (i : I) (h : Data p d) (v : Outer p)
    (a : p.a=0) (l : p.d=0) (f : K[X]) (m : f.natDegree≤2)
    (n : f.coeff 0 ≠ 0) (r : ∀ x w,Accepts d x w → eval x f=0) :
    Bound d 6 := by
  have nz : f≠0 := by
    intro z
    apply n
    rw [z,coeff_zero]
  obtain ⟨s,t,u⟩:=cap_roots nz m
  exact lift_list (three i h v a l) s t (fun x w e=>u x (r x w e))

theorem one_width (i : I) (h : Data p d) (v : Outer p)
    (a : p.a=0) (l : p.d=0) (m : evenMoment d 2≠0) : Bound d 3 := by
  classical
  apply lift_list (c:=1) (three i h v a l) {32*low7 p/evenMoment d 2} (by simp)
  intro r w e
  rw [mem_singleton,eq_div_iff m]
  have t := e 7 (by decide) (by decide)
  rw [at7 i h a l] at t
  calc
    r*evenMoment d 2 = 32*low7 p-32*(low7 p-r*evenMoment d 2/32) := by ring1
    _ = _ := by rw [t];ring1

end

end LinePairs

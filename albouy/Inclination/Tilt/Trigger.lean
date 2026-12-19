module

public import Tilt.Coordinates

/-! A varying edge must vanish somewhere on a normalized one-variable function field. -/
@[expose] public section
noncomputable section
namespace Tilt
open IntermediateField

variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {B : Type} [Field B] [Algebra B F] [CharZero B]
  {R w : F} {K : ℝ} {i j k : Edge F}

def Seed (R w : F) (i j k : Edge F) : Set F :=
  {R,w,i.A,i.B,i.d,j.A,j.B,j.d,k.A,k.B,k.d}

def Spans (R w : F) (i j k : Edge F) :=
  ∀ H : Subfield F, (∀ z, algebraMap ℝ F z ∈ H) → Seed R w i j k ⊆ H → ∀ z, z ∈ H

omit [CharZero B] in
theorem Spans.finite (h : Spans R w i j k)
    (inc : ∀ z, ∃ u : B, algebraMap ℝ F z = algebraMap B F u)
    (ha : Seed R w i j k ⊆ algebraicClosure B F) : FiniteDimensional B F := by
  let H := adjoin B (Seed R w i j k)
  have : (Seed R w i j k).Finite := by unfold Seed; simp
  have := this.to_subtype
  have : FiniteDimensional B H := finiteDimensional_adjoin
    (fun _ hx => (mem_algebraicClosure_iff.mp (ha hx)).isIntegral)
  have re (x : ℝ) : algebraMap ℝ F x ∈ H := by
    obtain ⟨b,hb⟩ := inc x
    rw [hb]; exact H.algebraMap_mem b
  have all := h H.toSubfield re (subset_adjoin _ _)
  exact Module.Finite.of_surjective H.val.toLinearMap (fun y => ⟨⟨y,all y⟩,rfl⟩)

omit [Algebra ℝ F] [CharZero B] in
theorem stable_hull {x v : F} (h : ∀ z : B, ∃ u : B, D (algebraMap B F z) = algebraMap B F u)
    (hx : D x ∈ hull (adjoin B {x}) v) :
    ∀ z : adjoin B {x}, D (algebraMap (adjoin B {x}) F z) ∈ hull (adjoin B {x}) v := by
  let L := adjoin B ({x} : Set F)
  let U := hull L v
  suffices ∀ y ∈ L, D y ∈ U from fun y => this _ y.property
  intro y hy
  have mid {a : F} (g : a ∈ L) : a ∈ U := middle v (⟨a,g⟩ : L)
  induction hy using adjoin_induction with
  | mem a ha => obtain rfl : a = x := ha; exact hx
  | algebraMap a =>
    obtain ⟨b,hb⟩ := h a
    rw [hb]
    exact mid (L.algebraMap_mem b)
  | add a b _ _ da db => rw [map_add]; exact U.add_mem da db
  | inv a ha da =>
    rw [D.leibniz_inv,smul_eq_mul]
    exact U.mul_mem (U.neg_mem (U.pow_mem (mid (L.inv_mem ha)) 2)) da
  | mul a b ha hb da db =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact U.add_mem (U.mul_mem (mid ha) db) (U.mul_mem (mid hb) da)

theorem Motion.build (m : Motion D R w K i j k) (hg : Spans R w i j k)
    (inc : ∀ z, ∃ u : B, algebraMap ℝ F z = algebraMap B F u)
    (hs : ∀ z : B, ∃ u : B, D (algebraMap B F z) = algebraMap B F u)
    (ht : Transcendental B i.d) (hz : i.h ∈ algebraicClosure (adjoin B {i.d}) F) :
    ∃ P : Place F, P.Point (algebraMap ℝ F) D i.d := by
  let L := adjoin B ({i.d} : Set F)
  let H := algebraicClosure L F
  have inL (z) : ∃ u : L, algebraMap ℝ F z = algebraMap L F u := by
    obtain ⟨u,hu⟩ := inc z
    exact ⟨⟨_,L.algebraMap_mem u⟩,hu⟩
  have re (x) : algebraMap ℝ F x ∈ H := by
    obtain ⟨v,hv⟩ := inL x
    rw [hv]; exact H.algebraMap_mem v
  have hd : i.d ∈ H := H.algebraMap_mem ⟨_,mem_adjoin_simple_self B i.d⟩
  obtain ⟨ha,hb⟩ := m.first.coords re hz
  have hr : R ∈ H := by
    have gr : R = (i.d^2-i.B^2)/i.A^2 := by
      rw [m.first.sq,add_sub_cancel_right,mul_div_cancel_right₀ _ (pow_ne_zero _ m.first.an)]
    rw [gr]; exact H.div_mem (H.sub_mem (pow_mem hd 2) (pow_mem hb 2)) (pow_mem ha 2)
  have y := m.first.others m.left m.second re ha hb hr
  have z := m.first.others m.right m.third re ha hb hr
  obtain ⟨ai,bi,ci⟩ := Edge.abc (i:=i) re ⟨ha,hb,hd⟩
  obtain ⟨aj,bj,cj⟩ := Edge.abc re y
  obtain ⟨ak,bk,ck⟩ := Edge.abc re z
  have wh := m.law.alg (stable_hull hs (m.first.d_hull ha hb hr hd)) hr
    (H.add_mem (H.add_mem ai aj) ak) (H.add_mem (H.add_mem bi bj) bk)
    (H.add_mem (H.add_mem ci cj) ck) (re K)
  have : FiniteDimensional L F := hg.finite inL (by
    simp only [Seed,Set.insert_subset_iff,Set.singleton_subset_iff]
    exact ⟨hr,wh,ha,hb,hd,y.1,y.2.1,y.2.2,z.1,z.2.1,z.2.2⟩)
  obtain ⟨P,p⟩ := Place.point D ht hs
  refine ⟨P,?_,p.zero,p.tame⟩
  intro x
  obtain ⟨b,hb⟩ := inc x
  rw [hb]
  exact p.inside b

theorem Motion.trigger (m : Motion D R w K i j k) (hg : Spans R w i j k)
    (hd : D i.d ≠ 0) : ∃ P : Place F, P.Point (algebraMap ℝ F) D i.d := by
  have ht := m.law.kill.trans D hd
  by_cases hz : IsAlgebraic (adjoin ℝ {i.d}) i.h
  · exact m.build hg (fun x => ⟨x,rfl⟩) (fun x => ⟨0,by rw [m.law.kill,map_zero]⟩)
      ht (mem_algebraicClosure_iff.mpr hz)
  let B := adjoin ℝ ({i.h} : Set F)
  have hh : i.h ∈ B := mem_adjoin_simple_self ℝ _
  have hs : D i.h ∈ B := by rw [m.first.dh]; exact B.neg_mem (B.add_mem B.one_mem (pow_mem hh 2))
  apply m.build (B:=B) hg (fun x => ⟨⟨_, B.algebraMap_mem x⟩,rfl⟩)
    (stable_adjoin D m.law.kill hs) (exchange ht hz)
  let L := adjoin B ({i.d} : Set F)
  exact (algebraicClosure L F).algebraMap_mem ⟨_,L.algebraMap_mem ⟨_,hh⟩⟩

end Tilt

module

public import Tilt.Exclusion

/-! Restriction to the finitely generated field of the normalized variables. -/
@[expose] public section
noncomputable section
namespace Tilt
open IntermediateField
variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F}

def stablePart (H : Subfield F) (D : Derivation ℤ F F) : Subfield F where
  carrier := {x | x ∈ H ∧ D x ∈ H}
  add_mem' := fun {_ _} x y => ⟨H.add_mem x.1 y.1, by rw [map_add]; exact H.add_mem x.2 y.2⟩
  neg_mem' := fun {_} x => ⟨H.neg_mem x.1,by rw [map_neg]; exact H.neg_mem x.2⟩
  zero_mem' := ⟨H.zero_mem,by rw [map_zero]; exact H.zero_mem⟩
  one_mem' := ⟨H.one_mem,by rw [D.map_one_eq_zero]; exact H.zero_mem⟩
  mul_mem' := fun {_ _} x y => ⟨H.mul_mem x.1 y.1,by
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact H.add_mem (H.mul_mem x.1 y.2) (H.mul_mem y.1 x.2)⟩
  inv_mem' := fun {_} x => ⟨H.inv_mem x.1,by
    rw [D.leibniz_inv,smul_eq_mul]
    exact H.mul_mem (H.neg_mem (pow_mem (H.inv_mem x.1) 2)) x.2⟩

def Edge.belongs (i : Edge F) (H : Subfield F) := i.A ∈ H ∧ i.B ∈ H ∧ i.d ∈ H

theorem Edge.belongs.inside {H : Subfield F} (e : i.belongs H) (re : ∀ x, algebraMap ℝ F x ∈ H) :
    i.a ∈ H ∧ i.b ∈ H ∧ i.c ∈ H := by
  have h : i.weight ∈ H := H.div_mem (H.neg_mem (re _)) (pow_mem e.2.2 3)
  exact ⟨H.mul_mem h (pow_mem e.1 2), H.mul_mem h (pow_mem e.2.1 2),
    H.mul_mem h (H.mul_mem e.1 e.2.1)⟩

theorem Turning.stable {H : Subfield F} (m : Turning D R i)
    (h : i.belongs H) (r : R ∈ H) (v : D R ∈ H) : i.belongs (stablePart H D) := by
  obtain ⟨u,z,t⟩ := h
  refine ⟨⟨u,m.dA.symm ▸ z⟩,⟨z,by rw [m.dB]; exact H.neg_mem u⟩,t,?_⟩
  rw [m.deriv]
  have two : (2 : F) ∈ H := ofNat_mem _ _
  exact H.div_mem (H.sub_mem (H.add_mem (H.mul_mem v (pow_mem u 2))
    (H.mul_mem (H.mul_mem (H.mul_mem two r) u) z))
    (H.mul_mem (H.mul_mem two u) z)) (H.mul_mem two t)

theorem Law.speed {H : Subfield F} {a b c : F} (l : Law D R w K a b c)
    (cg : c ∈ H) (wg : w ∈ H) : D R ∈ H := by
  rw [(eq_div_iff l.wn).mpr ((mul_comm _ _).trans l.spin)]
  exact H.div_mem (H.div_mem (H.mul_mem (ofNat_mem _ _) cg) (ofNat_mem _ _)) wg

theorem Law.stable {H : Subfield F} {a b c : F} (l : Law D R w K a b c)
    (re : ∀ x, algebraMap ℝ F x ∈ stablePart H D)
    (rg : R ∈ stablePart H D) (wg : w ∈ H)
    (ag : a ∈ stablePart H D) (bg : b ∈ stablePart H D)
    (cg : c ∈ stablePart H D) : w ∈ stablePart H D := by
  have : CharZero F := (RingHom.charZero_iff (algebraMap ℝ F).injective).mp inferInstance
  let S := stablePart H D
  by_cases e : D R = 0
  · have f := l.curve
    rw [e,map_zero] at f
    have ew : w = (a-b)/(algebraMap ℝ F K - R) := by
      apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm l.diff))).mpr
      field_simp [l.wn] at f
      linear_combination f/8
    rw [ew]
    exact S.div_mem (S.sub_mem ag bg) (S.sub_mem (re _) rg)
  have v : D R ∈ S := by
    refine ⟨rg.2,?_⟩
    rw [l.curve]
    exact H.add_mem (H.mul_mem (ofNat_mem _ _) (H.sub_mem rg.1 (re _).1))
      (H.div_mem (H.mul_mem (ofNat_mem _ _) (H.sub_mem ag.1 bg.1)) wg)
  rw [(eq_div_iff e).mpr l.spin]
  exact S.div_mem (S.div_mem (S.mul_mem (ofNat_mem _ _) cg) (ofNat_mem _ _)) v

theorem Motion.closed (m : Motion D R w K i j k) :
    ∀ x ∈ adjoin ℝ (Seed R w i j k), D x ∈ adjoin ℝ (Seed R w i j k) := by
  let L := adjoin ℝ (Seed R w i j k)
  let H := L.toSubfield
  let S := stablePart H D
  have re (x) : algebraMap ℝ F x ∈ S := ⟨L.algebraMap_mem x,by
    rw [m.law.kill]; exact H.zero_mem⟩
  have h : Seed R w i j k ⊆ H := subset_adjoin _ _
  simp only [Seed, Set.insert_subset_iff, Set.singleton_subset_iff] at h
  obtain ⟨r,u,ai,bi,di,aj,bj,dj,ak,bk,dk⟩ := h
  have hi : i.belongs H := ⟨ai,bi,di⟩
  have hj : j.belongs H := ⟨aj,bj,dj⟩
  have hk : k.belongs H := ⟨ak,bk,dk⟩
  have e (x) : algebraMap ℝ F x ∈ H := L.algebraMap_mem x
  have v := m.law.speed (H.add_mem (H.add_mem (hi.inside e).2.2 (hj.inside e).2.2)
    (hk.inside e).2.2) u
  have x := m.first.stable hi r v
  have y := m.second.stable hj r v
  have z := m.third.stable hk r v
  obtain ⟨a,b,c⟩ := x.inside re
  obtain ⟨a',b',c'⟩ := y.inside re
  obtain ⟨a'',b'',c''⟩ := z.inside re
  have g := m.law.stable re ⟨r,v⟩ u (S.add_mem (S.add_mem a a') a'')
    (S.add_mem (S.add_mem b b') b'') (S.add_mem (S.add_mem c c') c'')
  have sg : Seed R w i j k ⊆ S := by
    simp only [Seed, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨r,v⟩,g,x.1,x.2.1,x.2.2,y.1,y.2.1,y.2.2,z.1,z.2⟩
  suffices h : ∀ t ∈ L, t ∈ S from fun t ht => (h t ht).2
  intro t ht
  change t ∈ adjoin ℝ (Seed R w i j k) at ht
  induction ht using adjoin_induction with
  | mem _ hx => exact sg hx
  | algebraMap x => exact re x
  | add _ _ _ _ hx hy => exact S.add_mem hx hy
  | mul _ _ _ _ hx hy => exact S.mul_mem hx hy
  | inv _ _ hx => exact S.inv_mem hx

end Tilt

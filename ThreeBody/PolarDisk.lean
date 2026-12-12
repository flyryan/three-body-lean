module

public import ThreeBody.EndpointAngles

/-! # The closed shape disk as the image of a compact cylinder -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Shapes
open Variational
abbrev ClosedDisk := {z : DiskPoint // radius2 z ≤ 1/4}

def straightTo (z : DiskPoint) (t : ℝ) : DiskPoint :=
  (1/2+t*(z.1-1/2), t*z.2)

lemma straight_radius (z : DiskPoint) (t : ℝ) :
    radius2 (straightTo z t) = t^2*radius2 z := by
  unfold radius2 straightTo
  dsimp
  ring

lemma straight_mem {z : DiskPoint} (hz : Equator z) {t : ℝ} (ht : t ∈ unit) :
    radius2 (straightTo z t) ≤ 1/4 := by
  rw [straight_radius,show radius2 z = 1/4 from hz]
  linarith only [pow_le_pow_left₀ ht.1 ht.2 2]

lemma straight_zero (z : DiskPoint) : straightTo z 0 = pole := by simp [straightTo,pole]
lemma straight_one (z : DiskPoint) : straightTo z 1 = z := by simp [straightTo]

def radialMap (w : Cylinder) : ClosedDisk :=
  ⟨straightTo (contact w.1) w.2.val,straight_mem (contact_equator _) w.2.property⟩

theorem radial_cont : Continuous radialMap := by
  apply Continuous.subtype_mk
  unfold straightTo contact
  fun_prop

lemma disk_as_radius (z : ClosedDisk) :
    ∃ j : Directions, ∃ t ∈ unit, straightTo (contact j) t = z.val := by
  have hr : 0 ≤ radius2 z.val := add_nonneg (sq_nonneg _) (sq_nonneg _)
  rcases hr.eq_or_lt with h|h
  · have hr' : Equator (1,0) := by norm_num [Equator,radius2]
    obtain ⟨j,_⟩ := contact_surjective hr'
    refine ⟨j,0,left,?_⟩
    rw [straight_zero,pole]
    unfold radius2 at h
    have h1 : z.val.1-1/2 = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg z.val.2,sq_nonneg (z.val.1-1/2)])
    have h2 : z.val.2 = 0 := sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg z.val.2,sq_nonneg (z.val.1-1/2)])
    exact Prod.ext (sub_eq_zero.mp h1).symm h2.symm
  let t := 2*Real.sqrt (radius2 z.val)
  have ht : 0 < t := by unfold t; positivity
  have hsq : t^2 = 4*radius2 z.val := by
    unfold t
    rw [mul_pow,Real.sq_sqrt hr]
    norm_num
  have ht' : t ≤ 1 := (sq_le_sq₀ ht.le zero_le_one).mp (by linarith only [hsq,z.property])
  let r : DiskPoint := (1/2+(z.val.1-1/2)/t,z.val.2/t)
  have he : straightTo r t = z.val := by
    simp only [r,straightTo,add_sub_cancel_left,mul_div_cancel₀ _ ht.ne',add_sub_cancel,
      Prod.mk.eta]
  have hz := straight_radius r t
  rw [he] at hz
  have hh : Equator r := by
    apply mul_left_cancel₀ (sq_pos_of_pos ht).ne'
    linarith only [hz,hsq]
  obtain ⟨j,hj⟩ := contact_surjective hh
  exact ⟨j,t,⟨ht.le,ht'⟩,by rw [hj,he]⟩

theorem radial_surj : Function.Surjective radialMap := by
  intro z
  obtain ⟨j,t,ht,he⟩ := disk_as_radius z
  exact ⟨(j,⟨t,ht⟩),Subtype.ext he⟩

lemma radial_eq {a b : Cylinder} (he : radialMap a = radialMap b) :
    a.2.val = b.2.val ∧ (a.2.val = 0 ∨ contact a.1 = contact b.1) := by
  have hh : straightTo (contact a.1) a.2.val = straightTo (contact b.1) b.2.val :=
    congrArg Subtype.val he
  have hn := congrArg radius2 hh
  rw [straight_radius,straight_radius,show radius2 (contact a.1) = 1/4 from contact_equator _,
    show radius2 (contact b.1) = 1/4 from contact_equator _] at hn
  have ht := (sq_eq_sq₀ a.2.property.1 b.2.property.1).mp
    (by linarith only [hn] : a.2.val^2 = b.2.val^2)
  refine ⟨ht,?_⟩
  rw [← ht] at hh
  by_cases hz : a.2.val = 0
  · exact Or.inl hz
  right
  simp only [straightTo,Prod.mk.injEq,add_right_inj,mul_right_inj' hz,sub_left_inj] at hh
  exact Prod.ext hh.1 hh.2

theorem compact_cylinder : CompactSpace Cylinder := by
  let _ := directions_compact
  infer_instance

theorem compact_disk : CompactSpace ClosedDisk := by
  let _ := compact_cylinder
  exact isCompact_univ_iff.mp (by
    rw [← Set.range_eq_univ.mpr radial_surj]
    exact isCompact_range radial_cont)

end Shapes

end ThreeBody

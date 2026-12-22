module

public import SideLaw.Readings

/-! # The linear space traced by a pair of equilateral solutions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace

namespace ThreeBody.Space.Sides.Direct
open ThreeBody.Release
variable {M : Masses} {P V Q W R : Triple3} {r : ℝ}

def edges : Triple3 →ₗ[ℝ] Triple3 where
  toFun p := (a p,b p,c p)
  map_add' p q := by
    simp only [a,b,c,Prod.ext_iff,Prod.fst_add,Prod.snd_add]
    exact ⟨by module,by module,by module⟩
  map_smul' s p := by
    simp only [a,b,c,Prod.smul_fst,Prod.smul_snd,smul_sub, RingHom.id_apply,Prod.smul_mk]

abbrev Pair := Triple3 × Triple3

/-- Both triangles use the same two scalar coefficients. Each may translate
independently because the map to oriented edges kills translations. -/
def space (P V Q W : Triple3) : Submodule ℝ Pair :=
  (Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair)).comap
    (edges.prodMap edges)

def length (i j : ℝ) (d : ℝ × ℝ × ℝ) :=
  Real.sqrt (i^2*d.1 + 2*i*j*d.2.1 + j^2*d.2.2)

lemma edge_length (i j : ℝ) (u v : E) :
    ‖i • u + j • v‖ = length i j (data u v) := by
  rw [← Real.sqrt_sq (norm_nonneg _),← real_inner_self_eq_norm_sq]
  simp only [length,data,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm v u]
  congr 1
  ring

lemma triangle_lengths {i j : ℝ} (h : i • edges P + j • edges V = edges R) :
    distances R = (length i j (rows P V).1, length i j (rows P V).2.1,
        length i j (rows P V).2.2) := by
  change (‖(edges R).1‖,‖(edges R).2.1‖,‖(edges R).2.2‖) = _
  rw [← h]
  exact Prod.ext (edge_length i j (a P) (a V)) (Prod.ext (edge_length i j (b P) (b V))
    (edge_length i j (c P) (c V)))

lemma common (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    ∃ r, distances z.1 = (r,r,r) ∧ distances z.2 = (r,r,r) := by
  obtain ⟨i,j,h⟩ := Submodule.mem_span_pair.mp (show (edges z.1,edges z.2) ∈
    Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair) from hz)
  refine ⟨length i j (rows P V).1,?_,?_⟩
  · rw [triangle_lengths (P := P) (V := V) (i := i) (j := j) (congrArg Prod.fst h),
      ← hu.2,← hu.1]
  · rw [triangle_lengths (P := Q) (V := W) (i := i) (j := j) (congrArg Prod.snd h),
      ← he,← hu.2,← hu.1]

lemma ordinary (hs : 0 < M.spread P) (h : distances P = (r,r,r)) :
    Sundman.ordinary P := by
  simp only [distances,Prod.mk.injEq] at h
  have hr : 0 < r := by
    refine lt_of_le_of_ne (h.1 ▸ norm_nonneg (P.2.1-P.1)) ?_
    intro hz
    simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,
      norm_sub_rev P.2.2 P.1,h.1,h.2.1,h.2.2,← hz] at hs
    norm_num at hs
  unfold Sundman.ordinary Gaps.regular
  rw [gap_sum]
  simpa only [leftGap,rightGap,norm_sub_rev P.2.2 P.1,h.1,h.2.1,h.2.2] using
    (show 0 < r ∧ 0 < r ∧ 0 < r from ⟨hr,hr,hr⟩)

lemma acceleration (M : Masses) (h : distances P = (r,r,r)) :
    edges (M.accel P) = (-total M * (r^3)⁻¹) • edges P := by
  simp only [distances,Prod.mk.injEq] at h
  let k := -total M * (r^3)⁻¹
  change (a (M.accel P),b (M.accel P),c (M.accel P)) = (k • a P,k • b P,k • c P)
  rw [accelA,accelB,accelC]
  simp only [a,b,c,pull,h.1,h.2.1,h.2.2,Prod.mk.injEq]
  unfold k
  exact ⟨by module,by module,by module⟩

lemma stable (M : Masses) (hu : Uniform P V) (he : rows P V = rows Q W)
    {z : Pair} (hz : z ∈ space P V Q W) :
    (M.accel z.1,M.accel z.2) ∈ space P V Q W := by
  obtain ⟨r,ha,hb⟩ := common hu he hz
  rw [space, Submodule.mem_comap,LinearMap.prodMap_apply]
  dsimp only
  rw [acceleration M ha,acceleration M hb]
  exact Submodule.smul_mem _ _ (show (edges z.1,edges z.2) ∈
    Submodule.span ℝ ({(edges P,edges Q),(edges V,edges W)} : Set Pair) from hz)

end ThreeBody.Space.Sides.Direct

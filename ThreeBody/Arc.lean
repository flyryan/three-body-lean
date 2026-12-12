module

public import ThreeBody.Shapes
public import ThreeBody.Pole

/-! # Shape arcs from the equilateral pole to their first line -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P Q : Path E} {T S : ℝ}

lemma shape_identity (hp : 0 < P.I T) :
    ((P.shape T).1-1/2)^2 + (P.shape T).2^2 = (1-P.zeta T)/4 := by
  simp only [Path.shape,Path.zeta]
  field_simp
  unfold Path.I Path.detGram
  ring

lemma gram_from_lengths {x y u v : E} {s : ℝ}
    (h : ∀ i, equal.sep u v i = s*equal.sep x y i) :
    ‖u‖^2 = s^2*‖x‖^2 ∧ ‖v‖^2 = s^2*‖y‖^2 ∧ ⟪u,v⟫ = s^2*⟪x,y⟫ := by
  have a := congrArg (fun r : ℝ => r^2) (h 0)
  have b := congrArg (fun r : ℝ => r^2) (h 1)
  have c := congrArg (fun r : ℝ => r^2) (h 2)
  norm_num [Euler.sep,equal,Euler.symmetric,mul_pow,sq_dist] at a b c
  rw [← neg_smul,← neg_smul,sq_dist,sq_dist,neg_sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] at b
  refine ⟨c,by linarith only [a,b,c],?_⟩
  apply mul_left_cancel₀ (by positivity : Real.sqrt 3 ≠ 0)
  linarith only [a,b]

lemma shape_from_lengths {s : ℝ} (hs : 0 < s)
    (h : ∀ i, equal.sep (Q.x S) (Q.y S) i = s*equal.sep (P.x T) (P.y T) i) :
    Q.shape S = P.shape T := by
  obtain ⟨a,b,c⟩ := gram_from_lengths h
  simp only [Path.shape,Path.I,a,b,c,← mul_add]
  rw [mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne'),mul_div_mul_left _ _ (pow_ne_zero 2 hs.ne')]

namespace Motion
variable (H : Motion equal T P) (U : Unaligned P T)
include H U

theorem shape_limit : Tendsto P.shape (𝓝[>] (0:ℝ)) (𝓝 (1/2,0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 1-4*ε^2 < P.zeta t :=
    (H.pole_limit U).eventually (lt_mem_nhds (sub_lt_self _ (by positivity)))
  filter_upwards [hh,Ioo_mem_nhdsGT H.time] with t h ht
  have he := shape_identity (H.I_pos ht)
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
    rw [sq_abs]
    linarith only [he,h,sq_nonneg (P.shape t).2]
  · apply (sq_lt_sq₀ (abs_nonneg _) hε.le).mp
    rw [sq_abs]
    linarith only [he,h,sq_nonneg ((P.shape t).1-1/2)]

theorem same_shape (G : Motion equal S Q) (Z : Unaligned Q S)
    (h : P.shape T = Q.shape S) :
    ∀ t ∈ Ioo 0 T, Q.shape (S/T*t) = P.shape t := by
  obtain ⟨R,s,m⟩ := meeting_of_shape H.end_positive G.end_positive h
  exact fun _ ht => shape_from_lengths m.pos ((H.history G U Z m).2 _ ht)

end Motion

namespace FirstHit
variable (H : FirstHit equal T P)
include H

lemma end_area : P.zeta T = 0 := by simp [Path.zeta,H.line]

lemma latitude {z : ℝ} (hz : z ∈ Ioo (0:ℝ) 1) :
    ∃! t, t ∈ Ioo 0 T ∧ P.zeta t = z := by
  have ha := H.area_strict H.free (fun _ ht => H.off_pole ht)
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), z < P.zeta u :=
    (H.pole_limit H.free).eventually (lt_mem_nhds hz.2)
  obtain ⟨a,hz',ha'⟩ := (he.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT H.time))).exists
  have hs := Icc_subset_Icc_left (b := T) ha'.1.le
  have hc : ContinuousOn P.zeta (Icc a T) := by
    apply (continuousOn_const.mul (H.det_cont.mono hs)).div ((H.inertia_cont.mono hs).pow 2)
    intro t ht
    have hp := (H.I_pos ha').trans_le (H.inertia_strict.monotoneOn
      (Ioo_subset_Icc_self ha') (hs ht) ht.1)
    exact pow_ne_zero 2 hp.ne'
  obtain ⟨t,ht,hm⟩ := intermediate_value_Ioo' ha'.2.le hc
    (show z ∈ Ioo (P.zeta T) (P.zeta a) by rw [H.end_area]; exact ⟨hz.1,hz'⟩)
  have ht' : t ∈ Ioo 0 T := ⟨ha'.1.trans ht.1,ht.2⟩
  exact ⟨t,⟨ht',hm⟩,fun _ h => ha.injOn h.1 ht' (h.2.trans hm.symm)⟩

/-- An intersection in the open hemisphere forces the same equator point.
The normalized parameter u/T is then the same at the intersection. -/
theorem meet_inside (G : FirstHit equal S Q) {u v : ℝ} (hu : u ∈ Ioo 0 T) (hv : v ∈ Ioo 0 S)
    (he : P.shape u = Q.shape v) : u/T = v/S ∧ P.shape T = Q.shape S := by
  obtain ⟨R,s,m⟩ := meeting_of_shape (H.I_pos hu) (G.I_pos hv) he
  obtain ⟨_,ht,m',_⟩ := H.noncrossing G hu hv m
  constructor
  · have h1 := hu.1
    have h2 := H.time
    have h3 := G.time
    rw [div_eq_div_iff h2.ne' h3.ne',ht]
    field_simp
  · exact (shape_from_lengths m'.pos (fun i => by
      rw [m'.hx,m'.hy,equal.sep_scale R m'.pos])).symm

/-- Equator uniqueness includes all three binary points. -/
theorem meet_end (G : FirstHit equal S Q) (he : P.shape T = Q.shape S) :
    ∀ t ∈ Ioo 0 T, Q.shape (S/T*t) = P.shape t :=
  H.same_shape H.free G.toMotion G.free he

end FirstHit

end ThreeBody

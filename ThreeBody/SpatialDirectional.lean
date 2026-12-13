module

public import ThreeBody.SpatialInputFloor
public import ThreeBody.SpatialWindowShort

/-! # Bisection uses protection only up to the target in its own time direction -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace Shared

variable {j' n : ℕ} {C : Cache Sphere} {back₀ : Bool} {R₀ : ℝ}

lemma intermediate_time (H : Run M e z) (ht : stamp (globe M e z s) = T)
    (h₀ : 0 ≤ along back t) (h₁ : along back t ≤ along back s) :
    stamp (globe M e z t) ∈ Icc (min 0 T) (max 0 T) := by
  have hz : along back 0 = 0 := by cases back <;> simp [along]
  have h := clock_order H (read_zero H) (hz.le.trans h₀)
  have h' := clock_order H (T := stamp (globe M e z t)) rfl h₁
  rw [ht] at h'
  cases back <;> simp only [along,Bool.false_eq_true,ite_eq_left,ite_eq_right,
    not_false_eq_true,neg_zero,neg_le_neg_iff] at h h'
  · exact ⟨(min_le_left _ _).trans h,h'.trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans h',(neg_nonneg.mp h).trans (le_max_left _ _)⟩

theorem directional_cut {k : ℕ} (H : Run M e z) (hp : Fits P M e T ε b L)
    (hC : Accurate P M e (pack (z 0) 0) C) (hw : Corridor M e z T b)
    (ht : stamp (globe M e z s) = T) (hk : k ≤ P.steps)
    (hd : |along back s - (k:ℝ)*pitch (width M e)| ≤ pitch (width M e)/2) :
    Separates (centerTest P C T back) P.steps k := by
  have h₀ := width_pos M e
  have h₁ := (hw s (by rw [ht]; exact ⟨min_le_right _ _,le_max_right _ _⟩)).2
  refine ⟨hk,?_,?_⟩
  · intro j hj
    have hg := prior_center h₀ hp.fine.small hj hd
    have hh : 0 ≤ along back (Steps.center (width M e) back j) := by
      rw [along_center]
      exact mul_nonneg (by positivity) (pitch_pos h₀).le
    have h₂ := (hw _ (intermediate_time H ht hh
      (sub_nonneg.mp ((mul_nonneg (by positivity) hp.fine.mesh.le).trans hg)))).1
    exact prior_true hp.fine (by linarith only [h₂,hp.fine.pos] :
      b/2 ≤ (globe M e z (Steps.center (width M e) back j)).2.2)
      (hC.origin H back (hj.le.trans hk)) (clock_lead H hp.fine.pos hp.fine.mesh h₁ ht hg)
  intro j hj hl
  exact prior_false (globe_positive _ _ _ _) (hC.origin H back hj)
    (clock_order H ht (following_center h₀ hl hd))

theorem directional_cover (H : Run M e z) (hp : Fits P M e T ε b L)
    (hC : Accurate P M e (pack (z 0) 0) C) (hw : Corridor M e z T b)
    (ht : stamp (globe M e z s) = T) (hl : |s| ≤ L) :
    ∃ w ∈ (query P C T).1, ValidTicket T ε w := by
  let back := direction T
  obtain ⟨j,u,hj,hu,he,hd⟩ := locate_side (width_pos M e) hl (side_eq H ht)
  have hj' : j ≤ P.steps := by exact_mod_cast hj.trans hp.far
  have hf : frame M e z back j u = globe M e z s := by
    unfold frame refocus back
    rw [he]
  obtain ⟨hb,hs⟩ := hw s (by rw [ht]; exact ⟨min_le_right _ _,le_max_right _ _⟩)
  have hc := directional_cut H hp hC hw ht hj' hd
  rw [←hf] at hb hs ht
  obtain ⟨k,hk,hl',hr,hw',hi⟩ := neighbours hu hp.pos hp.fine.small
  have hn := node_cut H hp hC hj' hb hs ht (hu.le.trans (by norm_num)) hk hl' hr
  let v : Trial P := (back,⟨j,Nat.lt_succ_of_le hj'⟩,⟨k,Nat.lt_succ_of_le hk⟩)
  have hv : v ∈ (select P C back (compareAt P T)).1 :=
    narrow_hit (P := P) (j := v.2.1) (k := v.2.2) (q := centerTest P C T back)
      (r₀ := nodeTest P C T back) hc hn back
  refine ⟨C.ticket v,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
  exact uniform_bracket H hp.fine hb hs ht hl' hr hw' hi
    (hC.left_close H v ((edge_left _ _).trans hi))
    (hC.right_close H v ((edge_right _ _).trans hi))

end Shared

end Horizon

end ThreeBody.Space

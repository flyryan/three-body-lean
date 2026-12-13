module

public import ThreeBody.SpaceSharedCut
public import ThreeBody.SpaceSharedSign

/-! # Only two overlapping trials survive the search on a selected page -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

variable {C : Cache Sphere} {n : ℕ} {v : ℝ}

def key (n i : ℕ) : ℚ := left n (i+1)

lemma key_real (n i : ℕ) : (key n i : ℝ) = i * spacing n - 1/2 := by
  simp [key,left,spacing,div_eq_mul_inv]

lemma key_inside (hn : 0 < n) {i : ℕ} (hi : i ≤ n) : |(key n i:ℝ)| ≤ 1/2 := by
  have h := spacing_pos hn
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right hi' h.le
  have he : (n:ℝ)*spacing n = 1 := mul_inv_cancel₀ (by positivity)
  rw [key_real,abs_le]
  constructor <;> linarith only [hh,he,show 0 ≤ (i:ℝ)*spacing n by positivity]

lemma key_below (hn : 0 < n) {i : ℕ} (hi : i < k)
    (hl : (left n k:ℝ)+spacing n ≤ u) : (key n i:ℝ)+spacing n ≤ u := by
  have h : (i:ℝ) ≤ k - 1 := le_sub_iff_add_le.mpr (by exact_mod_cast hi)
  have he : (left n k:ℝ) = ((k:ℝ)-1)*spacing n - 1/2 := by
    simp [left,spacing,div_eq_mul_inv]
  rw [key_real]
  linarith only [mul_le_mul_of_nonneg_right h (spacing_pos hn).le,hl,he]

lemma key_above (hn : 0 < n) {i : ℕ} (hi : k < i)
    (hr : u+spacing n ≤ (right n k:ℝ)) : u ≤ (key n i:ℝ) := by
  have h : (k:ℝ)+1 ≤ i := by exact_mod_cast hi
  have he : (right n k:ℝ) = ((k:ℝ)+2)*spacing n - 1/2 := by
    simp [right,spacing,div_eq_mul_inv]
  rw [key_real]
  linarith only [mul_le_mul_of_nonneg_right h (spacing_pos hn).le,hr,he]

lemma page_prior (H : Run M e z) (hm : Margins M e T ε b h d)
    (hb : b ≤ (refocus M e z s u).2.2) (hs : b ≤ barrier (refocus M e z s u))
    (ht : stamp (refocus M e z s u) = T) (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2)
    (hl : v+h ≤ u) (ha : ‖refocus M e z s v - A‖ ≤ d) : prior false T d A = true := by
  apply prior_true hm (page_height H hu hv hb) ha
  apply clock_lead H hm.pos hm.mesh hs ht
  have hd := width_pos M e
  have hg := expanded_growth hd (abs_le.mp hv).1 (by linarith only [hl,hm.mesh]) (abs_le.mp hu).2
  change width M e / 2 * h ≤ (s + expanded (width M e) u) - (s + expanded (width M e) v)
  rw [add_sub_add_left_eq_sub]
  exact (mul_le_mul_of_nonneg_left (by linarith only [hl] : h ≤ u-v) (by positivity)).trans hg

lemma page_after (H : Run M e z) (ht : stamp (refocus M e z s u) = T)
    (hu : |u| ≤ 1/2) (hv : |v| ≤ 1/2) (hr : u ≤ v)
    (ha : ‖refocus M e z s v - A‖ ≤ d) : prior false T d A = false := by
  have he := (expanded_strict (width_pos M e)).monotoneOn
    (abs_lt.mp (hu.trans_lt (by norm_num))) (abs_lt.mp (hv.trans_lt (by norm_num))) hr
  apply prior_false (globe_positive _ _ _ _) ha
  exact clock_order (back := false) H ht (add_le_add_right he _)

def nodeTest (P : Plan) (C : Cache Sphere) (T : ℝ) (back : Bool) (j i : ℕ) :=
  prior false T ((1/2:ℝ)^P.bits) (C.node back j (i+1))

theorem node_cut (H : Run M e z) (hp : Fits P M e T ε b L)
    (hC : Accurate P M e (pack (z 0) 0) C) (hj : j ≤ P.steps)
    (hb : b ≤ (frame M e z back j u).2.2) (hs : b ≤ barrier (frame M e z back j u))
    (ht : stamp (frame M e z back j u) = T) (hu : |u| ≤ 1/2)
    (hk : k ≤ P.nodes) (hl : (left P.nodes k:ℝ) + spacing P.nodes ≤ u)
    (hr : u + spacing P.nodes ≤ (right P.nodes k:ℝ)) :
    Separates (nodeTest P C T back j) P.nodes k := by
  have ha (i : ℕ) (hi : i ≤ P.nodes) :
      ‖frame M e z back j (key P.nodes i) - C.node back j (i+1)‖ ≤ (1/2:ℝ)^P.bits :=
    hC.probe H _ hj (key_inside hp.pos hi)
      (hC.node _ _ hj _ (by omega) (key_inside hp.pos hi))
  refine ⟨hk,?_,?_⟩
  · intro i hi
    have h := hi.le.trans hk
    exact page_prior H hp.fine hb hs ht hu (key_inside hp.pos h)
      (key_below hp.pos hi hl) (ha _ h)
  intro i hi hg
  exact page_after H ht hu (key_inside hp.pos hi) (key_above hp.pos hg hr) (ha _ hi)

end Shared
end Horizon

end ThreeBody.Space

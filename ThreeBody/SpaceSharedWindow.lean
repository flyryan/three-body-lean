module

public import ThreeBody.SpaceSharedCenter
public import ThreeBody.SpaceSharedFour

/-! # One cached orbit for a continuum of physical times, with four final tests per query -/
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

variable {C : Cache Sphere} {R₀ : ℝ}

def compareAt (P : Plan) (T : ℝ) (back : Bool) :=
  prior back T ((1/2:ℝ)^P.bits)

def query (P : Plan) (C : Cache Sphere) (T : ℝ) :=
  shortlist P C (direction T) (compareAt P T)

def ValidTicket (T ε : ℝ) (w : Ticket P Sphere) :=
  Bracket T ε ((1/2:ℝ)^P.bits) (left P.nodes w.1.2.2) (right P.nodes w.1.2.2)
    w.2.1 w.2.2

theorem covered (H : Run M e z) (hp : Fits P M e T ε b L)
    (hC : Accurate P M e (pack (z 0) 0) C) (hw : Protected M e z b T)
    (ht : stamp (globe M e z s) = T) (hl : |s| ≤ L) :
    ∃ w ∈ (query P C T).1, ValidTicket T ε w := by
  let back := direction T
  obtain ⟨j,u,hj,hu,he,hd⟩ := locate_side (width_pos M e) hl (side_eq H ht)
  have hj' : j ≤ P.steps := by exact_mod_cast hj.trans hp.far
  have hf : frame M e z back j u = globe M e z s := by
    unfold frame refocus back
    rw [he]
  obtain ⟨hb,hs⟩ := hw s (by rw [ht])
  have hc := center_cut H hp hC hw ht hj' hd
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

lemma window_fits (hp : Fits P M e R₀ ε b L) (ht : |T| ≤ |R₀|) :
    Fits P M e T ε b L := by
  have hm := hp.fine
  refine ⟨hp.far,hp.pos,hm.pos,hm.tol,hm.mesh,hm.err,hm.small,hm.fits,?_⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right ht _) (by norm_num : (0:ℝ) ≤ 2)) hm.err).trans_lt hm.slack

lemma protected_start (H : Start M X V z) (h₀ : z 0 = prepare M X V i)
    (h : M.angular X V x y ≠ 0) (R₀ : ℝ) :
    Protected M (M.energyOf X V) z (protectionAt M X V x y i R₀) R₀ := by
  have hs := (starting_spin H x y).trans_ne h
  obtain ⟨_,_,hp⟩ := protection H.motion (Horizon.reserve_pos hs x y) (x := x) (y := y) rfl |R₀|
  rw [starting_spin H,h₀] at hp
  exact hp

/-- The same tables and the same global error allowance work for every
instant in the interval. Even the accepted index may depend on rounding. -/
theorem each_target (hi : Covers i X) (h : M.angular X V x y ≠ 0)
    (hp : Suitable P M X V x y i R₀ ε)
    (hC : Accurate P M (M.energyOf X V) (starting M X V i) C) (ht : |T| ≤ |R₀|) :
    ∃ w ∈ (query P C T).1, ValidTicket T ε w := by
  obtain ⟨z,H,h₀⟩ := (hi.ready M V).run
  have hw := protected_start H h₀ h R₀
  have hs : T ∈ range (fun u => stamp (globe M (M.energyOf X V) z u)) := by
    rw [H.motion.globe_range,H.motion.all_times ((starting_spin H x y).trans_ne h)]
    exact mem_univ _
  obtain ⟨s,hs⟩ := hs
  have hb := (controlled_start H h₀ h R₀).positive
  have hl := length_bound H.motion hb (fun u hu => (hw u hu).2)
    ((congrArg abs hs).le.trans ht)
  rw [starting,← h₀] at hC
  exact covered H.motion (window_fits hp ht) hC (fun u hu => hw u (hu.trans ht)) hs hl

end Shared
end Horizon

end ThreeBody.Space

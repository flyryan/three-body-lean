module
public import ThreeBody.SpaceRay
public import ThreeBody.SpatialContact
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

/-- The oriented edges 12, 23, 31 and their momenta follow the same cycle. -/
def reindex (p : Phase) : Phase := (Relabel.cycle p.1, Relabel.cycle p.2)

lemma R_reindex (p : Phase) : R (reindex p) = R p := by
  unfold R
  ring!

lemma vol_reindex (p : Phase) : vol (reindex p) = vol p := by
  unfold vol
  ring!

lemma K_reindex (M : Masses) (e : ℝ) (p : Phase) :
    K (Relabel.next M) e (reindex p) = K M e p := by
  simp only [K,vol_reindex]
  ring!

lemma Valid.cyclic (H : Valid M e p) : Valid (Relabel.next M) e (reindex p) := by
  refine ⟨(K_reindex M e p).trans H.energy, ?_, congrArg Relabel.cycle H.horizontal, ?_⟩
  · change Q p.1.2.1 + Q p.1.2.2 + Q p.1.1 = 0
    rw [add_comm _ (Q p.1.1), ← add_assoc]
    exact H.closed
  · change b₂ p + b₃ p + b₁ p = 0
    rw [add_comm _ (b₁ p), ← add_assoc]
    exact H.balanced

lemma centered_reindex (M : Masses) (X : Bodies E) :
    centered (Relabel.next M) (Relabel.cycle X) = Relabel.cycle (centered M X) := by
  have he : (Relabel.next M).center (Relabel.cycle X) = M.center X := by
    simp only [Masses.center, Masses.total, Relabel.next, Relabel.cycle]
    congr 1 <;> ac_rfl
  unfold centered
  rw [he]
  rfl

lemma Valid.position_reindex (H : Valid M e p) :
    pos (Relabel.next M) (reindex p) = Relabel.cycle (pos M p) := by
  have h := centered_reindex M (pos M p)
  rw [centered_id H.center] at h
  change centered (Relabel.next M) (0,Q p.1.2.1,-Q p.1.1) = _
  rw [← H.edges.2.1, ← H.edges.1]
  exact (anchor _ (Relabel.cycle (pos M p))).trans h

lemma Valid.same_reindex (H : Valid M e p) (I : Valid M e q) (h : pos M p = pos M q) :
    pos (Relabel.next M) (reindex p) = pos (Relabel.next M) (reindex q) := by
  rw [H.position_reindex,I.position_reindex,h]

lemma Valid.located (H : Valid M e p) {X : Bodies E} (h : pos M p = centered M X) :
    pos (Relabel.next M) (reindex p) = centered (Relabel.next M) (Relabel.cycle X) :=
  H.position_reindex.trans ((congrArg Relabel.cycle h).trans (centered_reindex M X).symm)

lemma zero_fiber (w : U) : ⟪J 0,w⟫ = 0 := by
  change ⟪Jmap 0,w⟫ = 0
  rw [map_zero,inner_zero_left]

lemma zero_B (w : U) : B 0 w = 0 := by
  change (1/2:ℝ) • Lmap 0 w = 0
  simp

lemma zero_P (w : U) : P 0 w = 0 := by simp [P]

lemma impact_coefficient {α c : ℝ} (ha : 0 < α) (w : U) :
    α * ‖w‖^2/8 - c = 0 ↔ ‖w‖^2 = 8*c/α := by
  rw [sub_eq_zero,div_eq_iff (by norm_num : (8:ℝ) ≠ 0),eq_div_iff ha.ne',mul_comm α,
    mul_comm c]

lemma α₁_pos (M : Masses) : 0 < α₁ M := add_pos (inv_pos.mpr M.h₁) (inv_pos.mpr M.h₂)
lemma c₁_pos (M : Masses) : 0 < c₁ M := mul_pos (mul_pos M.grav M.h₁) M.h₂

lemma K_at₁ (M : Masses) (e : ℝ) (hz : r₁ p = 0) :
    K M e p = r₂ p * r₃ p * d₁ M p := by
  simp only [K,vol,b₁_eq,hz,zero_smul,inner_zero_left,inner_zero_right,zero_mul,
    mul_zero,add_zero,sub_zero]

lemma Valid.impact₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) :
    ‖p.2.1‖^2 = 8*c₁ M/α₁ M := by
  obtain ⟨_,ha,hb,_⟩ := H.binary₁ hp hz
  have he := H.energy
  rw [K_at₁ _ _ hz] at he
  exact (impact_coefficient (α₁_pos M) _).mp ((mul_eq_zero.mp he).resolve_left
    (mul_pos ha hb).ne')

lemma Valid.moving₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) :
    0 < ‖p.2.1‖^2 := by
  rw [H.impact₁ hp hz]
  exact div_pos (mul_pos (by norm_num) (c₁_pos _)) (α₁_pos _)

theorem Valid.ray₁ (H : Valid M e p) (hp : 0 < R p) (hz : r₁ p = 0) : ‖ray p.2.1‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₁ hp hz)))

lemma α₂_pos (M : Masses) : 0 < α₂ M := add_pos (inv_pos.mpr M.h₂) (inv_pos.mpr M.h₃)
lemma c₂_pos (M : Masses) : 0 < c₂ M := mul_pos (mul_pos M.grav M.h₂) M.h₃

lemma K_at₂ (M : Masses) (e : ℝ) (hz : r₂ p = 0) :
    K M e p = r₃ p * r₁ p * d₂ M p :=
  (K_reindex M e p).symm.trans (K_at₁ (Relabel.next M) e (p := reindex p) hz)

lemma Valid.impact₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) :
    ‖p.2.2.1‖^2 = 8*c₂ M/α₂ M :=
  H.cyclic.impact₁ (by rwa [R_reindex]) hz

lemma Valid.moving₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) :
    0 < ‖p.2.2.1‖^2 :=
  H.cyclic.moving₁ (by rwa [R_reindex]) hz

theorem Valid.ray₂ (H : Valid M e p) (hp : 0 < R p) (hz : r₂ p = 0) : ‖ray p.2.2.1‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₂ hp hz)))

lemma α₃_pos (M : Masses) : 0 < α₃ M := add_pos (inv_pos.mpr M.h₃) (inv_pos.mpr M.h₁)
lemma c₃_pos (M : Masses) : 0 < c₃ M := mul_pos (mul_pos M.grav M.h₃) M.h₁

lemma K_at₃ (M : Masses) (e : ℝ) (hz : r₃ p = 0) :
    K M e p = r₁ p * r₂ p * d₃ M p :=
  (K_reindex M e p).symm.trans (K_at₂ (Relabel.next M) e (p := reindex p) hz)

lemma Valid.impact₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) :
    ‖p.2.2.2‖^2 = 8*c₃ M/α₃ M :=
  H.cyclic.impact₂ (by rwa [R_reindex]) hz

lemma Valid.moving₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) :
    0 < ‖p.2.2.2‖^2 :=
  H.cyclic.moving₂ (by rwa [R_reindex]) hz

theorem Valid.ray₃ (H : Valid M e p) (hp : 0 < R p) (hz : r₃ p = 0) : ‖ray p.2.2.2‖ = 1 :=
  ray_norm (norm_ne_zero_iff.mp (sq_pos_iff.mp (H.moving₃ hp hz)))


end ThreeBody.Space

open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

variable {q : Phase}

lemma zero_turn {u v w y : U} (hu : u = 0) (hv : v = 0)
    (hw : 0 < ‖w‖^2) (he : ‖w‖^2 = ‖y‖^2) (hd : ray w = ray y) :
    ∃ g : Turn, turn g u = v ∧ turn g w = y := by
  obtain ⟨g,hg⟩ := fiber_turn hw (ray_cancel hw he hd)
  exact ⟨g,by rw [hu,hv,map_zero],hg⟩

lemma pair_unique {a b : ℝ} {x y u v : E}
    (ha : 0 < a) (hb : 0 < b) (hx : a • x + b • y = 0)
    (hu : a • u + b • v = 0) (hd : x-y = u-v) : x = u ∧ y = v := by
  have h := sub_eq_sub_iff_sub_eq_sub.mp hd
  have hh : (a+b) • (x-u) = 0 := by
    rw [add_smul]
    calc
      _ = a • (x-u) + b • (y-v) := by rw [h]
      _ = 0 := by rw [smul_sub,smul_sub,sub_add_sub_comm,hx,hu,sub_zero]
  have he := (smul_eq_zero.mp hh).resolve_left (add_pos ha hb).ne'
  exact ⟨sub_eq_zero.mp he,sub_eq_zero.mp (h.symm.trans he)⟩

lemma Valid.far_turn₁ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₁ p)
    (hx : pos M p = pos M q) (hm : P₁ p = P₁ q) :
    ∃ g : Turn, turn g p.1.1 = q.1.1 ∧ turn g p.2.1 = q.2.1 := by
  have h : ⟪J p.1.1,p.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) H.horizontal
  have f : ⟪J q.1.1,q.2.1⟫ = 0 :=
    congrArg (fun u : Bodies ℝ => u.1) I.horizontal
  exact fiber_joint hr (H.same_edges I hx).1 h f hm

lemma Valid.short_turn₁ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₁ p = 0) (hz' : r₁ q = 0) (hd : ray p.2.1 = ray q.2.1) :
    ∃ g : Turn, turn g p.1.1 = q.1.1 ∧ turn g p.2.1 = q.2.1 :=
  zero_turn ((r₁_eq p).mp hz) ((r₁_eq q).mp hz') (H.moving₁ hp hz)
    ((H.impact₁ hp hz).trans (I.impact₁ hq hz').symm) hd

lemma Valid.far_turn₂ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₂ p)
    (hx : pos M p = pos M q) (hm : P₂ p = P₂ q) :
    ∃ g : Turn, turn g p.1.2.1 = q.1.2.1 ∧ turn g p.2.2.1 = q.2.2.1 :=
  H.cyclic.far_turn₁ I.cyclic hr (H.same_reindex I hx) hm

lemma Valid.short_turn₂ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₂ p = 0) (hz' : r₂ q = 0) (hd : ray p.2.2.1 = ray q.2.2.1) :
    ∃ g : Turn, turn g p.1.2.1 = q.1.2.1 ∧ turn g p.2.2.1 = q.2.2.1 :=
  H.cyclic.short_turn₁ I.cyclic (by rwa [R_reindex]) (by rwa [R_reindex]) hz hz' hd

lemma Valid.far_turn₃ (H : Valid M e p) (I : Valid M e q) (hr : 0 < r₃ p)
    (hx : pos M p = pos M q) (hm : P₃ p = P₃ q) :
    ∃ g : Turn, turn g p.1.2.2 = q.1.2.2 ∧ turn g p.2.2.2 = q.2.2.2 :=
  H.cyclic.far_turn₂ I.cyclic hr (H.same_reindex I hx) hm

lemma Valid.short_turn₃ (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hq : 0 < R q) (hz : r₃ p = 0) (hz' : r₃ q = 0) (hd : ray p.2.2.2 = ray q.2.2.2) :
    ∃ g : Turn, turn g p.1.2.2 = q.1.2.2 ∧ turn g p.2.2.2 = q.2.2.2 :=
  H.cyclic.short_turn₂ I.cyclic (by rwa [R_reindex]) (by rwa [R_reindex]) hz hz' hd


end ThreeBody.Space

open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

variable {q : Phase}

lemma Valid.pair₁ (H : Valid M e p) (hz : r₁ p = 0) :
    r₂ p • P₂ p + r₃ p • P₃ p = 0 := by
  have h := H.weighted
  rw [hz,zero_smul,zero_add] at h
  exact h

theorem Valid.contact₁_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₁ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).2.2 = (vel M q).2.2) (hd : ray p.2.1 = ray q.2.1) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨a₁,a₂,a₃⟩ := H.same_radii I hx
  have hq : 0 < R q := by rw [R,← a₁,← a₂,← a₃]; exact hp
  have hz' := a₁.symm.trans hz
  obtain ⟨_,hj,hk,_⟩ := H.binary₁ hp hz
  have hm := momentum₃ M p
  rw [hy,momentum₃] at hm
  have hw := I.pair₁ hz'
  rw [← a₂,← a₃] at hw
  obtain ⟨h₂,h₃⟩ := pair_unique hj hk (H.pair₁ hz) hw hm.symm
  obtain ⟨g₁,u₁,w₁⟩ := H.short_turn₁ I hp hq hz hz' hd
  obtain ⟨g₂,u₂,w₂⟩ := H.far_turn₂ I hj hx h₂
  obtain ⟨g₃,u₃,w₃⟩ := H.far_turn₃ I hk hx h₃
  refine ⟨(g₁,g₂,g₃),?_⟩
  simp only [rotate_apply,turnTriple,u₁,u₂,u₃,w₁,w₂,w₃]

lemma Valid.pair₂ (H : Valid M e p) (hz : r₂ p = 0) :
    r₃ p • P₃ p + r₁ p • P₁ p = 0 :=
  H.cyclic.pair₁ hz

theorem Valid.contact₂_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₂ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).1 = (vel M q).1) (hd : ray p.2.2.1 = ray q.2.2.1) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨g,h⟩ := H.cyclic.contact₁_turns I.cyclic (by rwa [R_reindex]) hz
    (H.same_reindex I hx) hy hd
  exact ⟨Relabel.cycle (Relabel.cycle g),congrArg (reindex ∘ reindex) h⟩

lemma Valid.pair₃ (H : Valid M e p) (hz : r₃ p = 0) :
    r₁ p • P₁ p + r₂ p • P₂ p = 0 :=
  H.cyclic.pair₂ hz

theorem Valid.contact₃_turns (H : Valid M e p) (I : Valid M e q) (hp : 0 < R p)
    (hz : r₃ p = 0) (hx : pos M p = pos M q)
    (hy : (vel M p).2.1 = (vel M q).2.1) (hd : ray p.2.2.2 = ray q.2.2.2) :
    ∃ g : Turns, Space.rotate g p = q := by
  obtain ⟨g,h⟩ := H.cyclic.contact₂_turns I.cyclic (by rwa [R_reindex]) hz
    (H.same_reindex I hx) hy hd
  exact ⟨Relabel.cycle (Relabel.cycle g),congrArg (reindex ∘ reindex) h⟩


end ThreeBody.Space

open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma ray_root {α c : ℝ} (ha : 0 < α) (hc : 0 < c) {d : E} (hd : ‖d‖ = 1) :
    ∃ w : U, α * ‖w‖^2 / 8 - c = 0 ∧ ray w = d := by
  have hh : 0 < 8*c/α := by positivity
  obtain ⟨w,hw⟩ := Q_surjective ((8*c/α) • d)
  have he : ‖w‖^2 = 8*c/α := by
    rw [← Q_norm,hw,norm_smul,Real.norm_eq_abs,abs_of_pos hh,hd,mul_one]
  exact ⟨w,(impact_coefficient ha w).mpr he,by rw [ray_eq,he,hw,inv_smul_smul₀ hh.ne']⟩

lemma opposite_roots {x y z : E} (h : x = y) (g : y ≠ z) :
    ∃ u v : U, Q u = z-y ∧ Q v = x-z ∧ 0 < ‖u‖^2 ∧ 0 < ‖v‖^2 ∧ ‖u‖^2 = ‖v‖^2 := by
  obtain ⟨u,hu⟩ := Q_surjective (z-y)
  obtain ⟨v,hv⟩ := Q_surjective (x-z)
  refine ⟨u,v,hu,hv,?_⟩
  rw [← Q_norm,← Q_norm,hu,hv,h,norm_sub_rev z]
  have hs := norm_pos_iff.mpr (sub_ne_zero.mpr g)
  exact ⟨hs,hs,rfl⟩

lemma outside_pair {a : ℝ} (ha : 0 < a) (v : E) :
    a⁻¹ • ((a/2) • v - -((a/2) • v)) = v := by
  rw [show (a/2) • v - -((a/2) • v) = a • v by module,inv_smul_smul₀ ha.ne']

lemma position_of_gaps {q : Bodies E} (M : Masses)
    (h₁ : Q p.1.1 = q.2.1 - q.1) (h₃ : Q p.1.2.2 = q.1 - q.2.2) :
    pos M p = centered M q := by
  rw [pos,h₁,h₃,anchor]

lemma closed_of_gaps {q : Bodies E}
    (h₁ : Q p.1.1 = q.2.1 - q.1) (h₂ : Q p.1.2.1 = q.2.2 - q.2.1)
    (h₃ : Q p.1.2.2 = q.1 - q.2.2) : closure p = 0 := by
  rw [closure,h₁,h₂,h₃]
  abel

lemma Q_zero : Q 0 = 0 := norm_eq_zero.mp (by simp [Q_norm])

end ThreeBody.Space

open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

/-- The momentum correction is a sum over the three directed edges. -/
lemma field_reindex (M : Masses) (e : ℝ) (p : Phase) :
    field (Relabel.next M) e (reindex p) = reindex (field M e p) := by
  have shift : delta (Relabel.next M) e (reindex p) = delta M e p := by
    unfold delta
    rw [R_reindex,add_comm _ (db _ _ (X₃ _ _) _),← add_assoc]
    rfl
  unfold field
  rw [shift]
  rfl

lemma β_reindex (M : Masses) (e : ℝ) (p : Phase) :
    β (Relabel.next M) e (reindex p) = β M e p := by
  have hs (q : Phase) : sizeSq (reindex q) = sizeSq q := by
    rw [sizeSq,sizeSq,R_reindex]
    ring!
  have hr (q : Phase) : rateR (reindex p) (reindex q) = rateR p q := by
    unfold rateR
    ring!
  simp only [β,weight,leak,field_reindex,hs,hr,R_reindex,vol_reindex]

lemma Run.cyclic (H : Run M e z) :
    Run (Relabel.next M) e (fun s => reindex (z s)) := by
  refine ⟨fun s => ⟨?_,?_⟩, fun s => (H.valid s).cyclic⟩
  · rw [R_reindex]
    exact (H.full s).1
  have d := (H.full s).2
  rw [flow,β_reindex,field_reindex]
  exact (d.fst.snd.fst.prodMk (d.fst.snd.snd.prodMk d.fst.fst)).prodMk
    (d.snd.snd.fst.prodMk (d.snd.snd.snd.prodMk d.snd.fst))

theorem Run.ray₁_limit (H : Run M e z) (hz : r₁ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).2.1 - (pos M (z s)).1))
      (𝓝[≠] t) (𝓝 (ray (z t).2.1)) := by
  have hp := (H.full t).1
  have hd := (H.full t).2
  have hv := H.valid t
  obtain ⟨hu,ha,hb,hx⟩ := hv.binary₁ hp hz
  have hu' : HasDerivAt (fun s => (z s).1.1) (β M e (z t) • X₁ M (z t)) t :=
    hd.fst.fst
  have hX : X₁ M (z t) ≠ 0 := hx
  have h := ray_slope hu' hu (smul_ne_zero (β_pos M e _).ne' hX)
  rw [ray_smul (β_pos M e _).ne',X₁,impact_ray _ (mul_pos (mul_pos (α₁_pos _) ha) hb) hu] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change unitEdge (Q (z s).1.1) = _
  rw [← (H.valid s).edges.1]
  rfl

theorem Run.ray₂_limit (H : Run M e z) (hz : r₂ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).2.2 - (pos M (z s)).2.1))
      (𝓝[≠] t) (𝓝 (ray (z t).2.2.1)) := by
  have h := H.cyclic.ray₁_limit hz
  simp_rw [(H.valid _).position_reindex] at h
  exact h

theorem Run.ray₃_limit (H : Run M e z) (hz : r₃ (z t) = 0) :
    Tendsto (fun s => unitEdge ((pos M (z s)).1 - (pos M (z s)).2.2))
      (𝓝[≠] t) (𝓝 (ray (z t).2.2.2)) := by
  have h := H.cyclic.ray₂_limit hz
  simp_rw [(H.valid _).position_reindex] at h
  exact h


end ThreeBody.Space

open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

theorem lift_contact₁ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.1 = X.2.1) (hy : X.2.1 ≠ X.2.2) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₁ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).2.2 = v ∧ ray p.2.1 = d := by
  obtain ⟨w,hw,hr⟩ := ray_root (α₁_pos M) (c₁_pos M) hd
  obtain ⟨u,y,h₂,h₃,hu,hy',he⟩ := opposite_roots hx hy
  let b := (M.m₃/2) • v
  let p : Phase := ((0,u,y),w,canon u b,canon y (-b))
  have h₁ : Q (0:U) = X.2.1 - X.1 := by rw [hx,sub_self,Q_zero]
  have hz : r₁ p = 0 := (r₁_eq p).mpr rfl
  have hp : 0 < R p := by
    have hj : 0 < r₂ p := hu
    have hk : 0 < r₃ p := hy'
    rw [R,hz]
    positivity
  refine ⟨p,⟨?_,closed_of_gaps (p := p) (q := X) h₁ h₂ h₃,?_,?_⟩,hp,hz,
    position_of_gaps (p := p) M h₁ h₃,?_,hr⟩
  · have h₀ : d₁ M p = 0 := hw
    rw [K_at₁ M e hz,h₀,mul_zero]
  · simp only [fiber,p,zero_fiber,canon_horizontal]
    rfl
  · simp only [gauge,b₁,b₂,b₃,p,zero_B,canon_B,he]
    module
  · change M.m₃⁻¹ • (P u (canon u b) - P y (canon y (-b))) = v
    rw [canon_P hu,canon_P hy']
    exact outside_pair M.h₃ v

theorem lift_contact₂ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.1 = X.2.2) (hy : X.2.2 ≠ X.1) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₂ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).1 = v ∧ ray p.2.2.1 = d := by
  obtain ⟨p,h,hp,hz,hX,hv,hr⟩ :=
    lift_contact₁ (Relabel.next M) e (Relabel.cycle X) v d hx hy hd
  exact ⟨reindex (reindex p), h.cyclic.cyclic, by rwa [R_reindex,R_reindex],
    hz, h.cyclic.located (h.located hX), hv, hr⟩

theorem lift_contact₃ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.2 = X.1) (hy : X.1 ≠ X.2.1) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₃ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).2.1 = v ∧ ray p.2.2.2 = d := by
  obtain ⟨p,h,hp,hz,hX,hv,hr⟩ :=
    lift_contact₂ (Relabel.next M) e (Relabel.cycle X) v d hx hy hd
  exact ⟨reindex (reindex p), h.cyclic.cyclic, by rwa [R_reindex,R_reindex],
    hz, h.cyclic.located (h.located hX), hv, hr⟩


end ThreeBody.Space

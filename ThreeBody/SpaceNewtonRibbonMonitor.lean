module

public import ThreeBody.SpaceNewtonRibbonReadout

/-! # Exclude unmarked close approaches on entire panels -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon
open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U V : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}

def hi (r : Coeff) : ℤ := 2*r.headD 0 + cost r
def high (f : Table) : ℤ := 2*(left f).headD 0 + mass f

lemma ev_hi (r : Coeff) (hx : |x| ≤ 1) : ev r x ≤ (hi r:ℝ) := by
  cases r with
  | nil => simp [hi,ev,cost]
  | cons a r =>
    have hu : |x * ev r x| ≤ cost r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (eval_cost r hx)
    simp only [hi,List.headD_cons,ev,cost]
    push_cast
    linarith [neg_le_abs (a:ℝ),(abs_le.mp hu).2]

lemma high_ge (f : Table) (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    val f x t ≤ (high f:ℝ) := by
  cases f with
  | nil => simp [high,left,val,mass]
  | cons a r =>
    have hu : |t * val r x t| ≤ mass r := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (val_cost r hx ht)
    have he := ev_hi a hx
    simp only [high,left,List.headD_cons,val,mass,hi] at he ⊢
    push_cast at he ⊢
    linarith [(abs_le.mp hu).2]

structure Monitor where
  size : ℕ
  data : Table
  floor : ℚ
  de : ℚ
  pe : ℚ
  se : ℚ

def monitor (C : Setup) (g : Sheet) (r : Bill) (i : Pair) : Monitor :=
  ⟨C.size,optic g i,(pick i g.optics).guard C.size,rangeFee C g r,
    radialFee C.size g r,slopeFee C.size g r⟩

def Monitor.Resolved (b : Monitor) (M : Masses) (F : ℝ → Triple3) (i : Pair)
    (s h x : ℝ) : Prop :=
  Readout M F i s h b.size b.data x b.floor b.de b.pe b.se ∧ 0 < (b.floor:ℝ)

theorem Paid.resolved (hg : Paid C b₁ g r₁) (hl : C.model.Matches M₀)
    (hn : Tight.Nearby C.model C.perturb M) (H : Dynamics M F)
    (hx : |x| ≤ 1) (hb : At C.size b₁ x F) (i : Pair) :
    (monitor C g r₁ i).Resolved M F i (b₁.time C.size x) (timeValue C.size g.span x) x :=
  ⟨hg.readout hl hn H hx hb i,hg.fence.away.trans_le (hg.fence.guard i)⟩

def Monitor.slope (b : Monitor) :=
  b.floor * ((low (diff (diff b.data)):ℚ)/b.size) - b.se
def Monitor.Up (b : Monitor) : Prop := 0 < low (diff (diff b.data)) ∧ 0 < b.slope
def Monitor.Pos (b : Monitor) (z : ℤ) : Prop :=
  0 < z ∧ b.pe < b.floor * ((z:ℚ)/b.size)
def Monitor.Neg (b : Monitor) (z : ℤ) : Prop :=
  z < 0 ∧ b.floor * ((z:ℚ)/b.size) < -b.pe
def Monitor.Miss (b : Monitor) : Prop :=
  3/5 ≤ b.floor ∨ b.Pos (low (diff b.data)) ∨ b.Neg (high (diff b.data)) ∨
    (b.Up ∧ (b.Pos (lo (left (diff b.data))) ∨ b.Neg (hi (right (diff b.data)))))

instance (b : Monitor) : Decidable b.Up := by unfold Monitor.Up; infer_instance
instance (b : Monitor) : Decidable b.Miss := by
  unfold Monitor.Miss Monitor.Pos Monitor.Neg
  infer_instance

namespace Monitor.Resolved
variable {b : Monitor} (hb : b.Resolved M F i₀ s h x)
include hb

lemma lower (hu : b.Up) (ht : t ∈ Icc (0:ℝ) 1) :
    (b.slope:ℝ) ≤ rise M F i₀ s h t := by
  have hi := atScale_low (diff (diff b.data)) b.size hb.1.parameter (in_unit ht)
  have ha : 0 ≤ (((low (diff (diff b.data)):ℚ)/b.size:ℚ):ℝ) := by
    exact_mod_cast (show 0 ≤ (low (diff (diff b.data)):ℚ)/b.size from
      div_nonneg (by exact_mod_cast hu.1.le) (by positivity))
  have he := mul_le_mul (hb.1.positive t ht) hi ha
    (hb.2.le.trans (hb.1.positive t ht))
  rw [Monitor.slope,Rat.cast_sub,Rat.cast_mul]
  linarith only [he,(abs_le.mp (hb.1.slope t ht)).1,sq_nonneg (atScale b.size (diff b.data) x t)]

lemma rising (hu : b.Up) : StrictMonoOn (ray F i₀ s h) (Icc (0:ℝ) 1) :=
  hb.1.law.rising (fun _ ht => lt_of_lt_of_le
    (show 0 < (b.slope:ℝ) by exact_mod_cast hu.2) (hb.lower hu ht))

lemma pos {m : ℤ} (ht : t ∈ Icc (0:ℝ) 1) (hm : b.Pos m) (hv : (m:ℝ) ≤ val (diff b.data) x t) :
    0 < ray F i₀ s h t := by
  have hi := div_le_div_of_nonneg_right hv (Nat.cast_nonneg b.size)
  have hp : 0 ≤ (m:ℝ)/b.size := div_nonneg (by exact_mod_cast hm.1.le) (by positivity)
  have hd := mul_le_mul (hb.1.positive t ht) hi hp (hb.2.le.trans (hb.1.positive t ht))
  have he := (Rat.cast_lt (K:=ℝ)).mpr hm.2
  push_cast at he
  have hu := (abs_le.mp (hb.1.radial t ht)).1
  unfold atScale at hu hd
  linarith only [hd,he,hu]

lemma neg {m : ℤ} (ht : t ∈ Icc (0:ℝ) 1) (hm : b.Neg m) (hv : val (diff b.data) x t ≤ (m:ℝ)) :
    ray F i₀ s h t < 0 := by
  have hi := div_le_div_of_nonneg_right hv (Nat.cast_nonneg b.size)
  have hp : (m:ℝ)/b.size ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast hm.1.le) (by positivity)
  have hd := (mul_le_mul_of_nonneg_left hi (hb.2.le.trans (hb.1.positive t ht))).trans
    (mul_le_mul_of_nonpos_right (hb.1.positive t ht) hp)
  have he := (Rat.cast_lt (K:=ℝ)).mpr hm.2
  push_cast at he
  have hu := (abs_le.mp (hb.1.radial t ht)).2
  unfold atScale at hu hd
  linarith only [hd,he,hu]

theorem missed (hm : b.Miss) (ht : t ∈ Icc (0:ℝ) 1) : ¬ Visit F i₀ (s+h*t) := by
  intro hv
  have hz : ray F i₀ s h t = 0 :=
    hb.1.law.zero ht ((shift_min hb.1.forward.ne').mpr hv.2)
  rcases hm with hf|hp|hn|⟨hu,hl|hr⟩
  · exact (not_lt_of_ge ((show (3:ℝ)/5 ≤ b.floor by simpa using (Rat.cast_le (K:=ℝ)).mpr hf).trans
      (hb.1.floor t ht))) hv.1
  · exact (hb.pos ht hp (low_le _ hb.1.parameter (in_unit ht))).ne' hz
  · exact (hb.neg ht hn (high_ge _ hb.1.parameter (in_unit ht))).ne hz
  · have h₀ := left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
    have ha := hb.pos h₀ hl (by rw [val_left]; exact lo_le _ hb.1.parameter)
    exact (ha.trans_le ((hb.rising hu).monotoneOn h₀ ht ht.1)).ne' hz
  · have h₁ := right_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)
    have ha := hb.neg h₁ hr (by rw [val_right]; exact ev_hi _ hb.1.parameter)
    exact (((hb.rising hu).monotoneOn ht h₁ ht.2).trans_lt ha).ne hz

end Monitor.Resolved

end Ribbon

end Newton

end ThreeBody.Space

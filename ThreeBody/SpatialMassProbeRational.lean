module

public import ThreeBody.SpatialMassProbeCast

/-! # Fixed-size rational certificates on both sides of the first transition -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace MassProbe
open Rarity.Arc Rarity.Opt Rarity.MassBand
variable {q b c s t k r u v G x y e : ℝ} {N n i j : ℕ} {M : Masses}
variable {a d f w h z l o p : ℝ}
variable {m D X R : ℝ}

def curve (z : ℚ) := 1+z*(1-z)/(z-(1-z))^2

/-- The common comparisons amount to rational inequalities. -/
def box (q z t w : ℚ) : Prop :=
  11<q ∧ q≤11/(94006/100000) ∧ 0<z ∧ z<1/2 ∧
  29/100≤w ∧ w≤36/100 ∧ 7/10000≤t ∧ t≤11/10000 ∧
  295/1000≤curve z*t ∧ curve z*t≤301/1000

def yes (q z t w : ℚ) : Prop := box q z t w ∧ includePoint (curve z) (11/q) t w
def no (q z t w m : ℚ) : Prop := box q z t w ∧ 0<m ∧ exclude (curve z) (11/q) t w m

structure Input (q z t w : ℝ) : Prop where
  ratio : 0<q
  share : 0<z ∧ z<1/2
  offset : 11/q∈Icc floorLevel (1:ℝ)
  normal : w∈Icc (29/100:ℝ) (36/100)
  site : Hot t (parameter z (1-z)*t)

variable {Q Z T W N : ℚ}

lemma curve_cast (Z : ℚ) : (curve Z:ℝ)=parameter Z (1-Z) := by
  unfold curve parameter
  push_cast
  rfl

lemma box.input (h : box Q Z T W) : Input Q Z T W := by
  unfold box at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hi,hj,hk⟩ := h
  have hq : (0:ℝ)<Q := by exact_mod_cast (show (0:ℚ)<Q by linarith only [ha])
  refine ⟨hq,⟨by exact_mod_cast hc,by simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_lt (K:=ℝ)).mpr hd⟩,⟨lower hq ?_,?_⟩,
    ⟨by simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr he,by simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hf⟩,
    ⟨by simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hg,by simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hi,?_,?_⟩⟩
  · unfold MassBand.cap floorLevel
    simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hb
  · rw [div_le_one hq]
    exact_mod_cast ha.le
  · rw [←curve_cast]
    simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hj
  rw [←curve_cast]
  simpa only [Rat.cast_one,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_div] using (Rat.cast_le (K:=ℝ)).mpr hk

end MassProbe
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

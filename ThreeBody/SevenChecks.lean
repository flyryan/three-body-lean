module

public import ThreeBody.SevenArithmetic

/-! # What integer inequalities imply about all real inputs and the nominal output -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven
namespace Output
variable {o : Output} {b : Box} {x y : ℝ} {a c : ℤ}

def band (o : Output) (a c : ℤ) : Prop :=
  a*base < 1000*(o.head-o.pad) ∧ 1000*(o.head+o.pad) < c*base

def fits (o : Output) (b : Box) : Prop :=
  b.lo*o.denom ≤ o.lower * 2^b.bits ∧ o.upper * 2^b.bits ≤ b.hi*o.denom

def rounds (o : Output) : Prop :=
  (2*o.micro-1)*o.denom < 2000000*o.lower ∧ 2000000*o.upper < (2*o.micro+1)*o.denom

def checked (o : Output) : Prop :=
  o.tail.length = 12 ∧ (o.radius:ℤ)*10^26 < 22*base ∧
  o.run72.bits = 288 ∧ o.run144.bits = 240 ∧
  o.fits o.run72 ∧ o.fits o.run144 ∧ o.rounds

instance (o : Output) (a c : ℤ) : Decidable (o.band a c) := by unfold band; infer_instance

instance (o : Output) : Decidable o.checked := by
  unfold checked fits rounds
  infer_instance

theorem bound (H : o.band a c) (hx : |x| ≤ 1) (h : o.encloses x y) :
    (a:ℝ)/1000 < y ∧ y < (c:ℝ)/1000 := by
  have ha : (a:ℝ)*base < 1000*((o.head:ℝ)-o.pad) := by exact_mod_cast H.1
  have hb : 1000*((o.head:ℝ)+o.pad) < (c:ℝ)*base := by exact_mod_cast H.2
  have hh := abs_le.mp (envelope hx h)
  constructor <;> apply lt_of_mul_lt_mul_right _ base_pos.le <;> linarith only [ha,hb,hh.1,hh.2]

theorem denom_pos (o : Output) : 0 < (o.denom:ℝ) := by
  have := base_pos
  simp only [denom,Int.cast_mul,factor,Int.cast_pow,Int.cast_ofNat]
  positivity

theorem inside (H : o.fits b) (h : o.encloses (1/2) y) : b.contains y := by
  have ha : (b.lo:ℝ)*o.denom ≤ (o.lower:ℝ)*2^b.bits := by exact_mod_cast H.1
  have hb : (o.upper:ℝ)*2^b.bits ≤ (b.hi:ℝ)*o.denom := by exact_mod_cast H.2
  have hn := nominal h
  have hc := mul_le_mul_of_nonneg_right hn.1 (by positivity : 0 ≤ (2:ℝ)^b.bits)
  have hd := mul_le_mul_of_nonneg_right hn.2 (by positivity : 0 ≤ (2:ℝ)^b.bits)
  constructor <;> apply le_of_mul_le_mul_right _ o.denom_pos <;> linarith only [ha,hb,hc,hd]

theorem rounding (H : o.rounds) (h : o.encloses (1/2) y) :
    |y - (o.micro:ℝ)/1000000| < 1/2000000 := by
  have ha : (2*(o.micro:ℝ)-1)*o.denom < 2000000*(o.lower:ℝ) := by exact_mod_cast H.1
  have hb : 2000000*(o.upper:ℝ) < (2*(o.micro:ℝ)+1)*o.denom := by exact_mod_cast H.2
  have hn := nominal h
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_right _ o.denom_pos.le <;> linarith only [ha,hb,hn.1,hn.2]

theorem nominal_agreement (H : o.checked) (h : o.encloses (1/2) y) :
    o.run72.contains y ∧ o.run144.contains y ∧ |y-(o.micro:ℝ)/1000000| < 1/2000000 := by
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := H
  exact ⟨inside h₁ h,inside h₂ h,rounding h₃ h⟩

theorem width_lt (H : o.checked) : o.width < 22/10^26 := by
  have ha : (o.radius:ℝ)*10^26 < 22*(base:ℝ) := by exact_mod_cast H.2.1
  exact (div_lt_div_iff₀ base_pos (by positivity)).mpr ha

theorem nonempty (o : Output) (x : ℝ) : o.encloses x (o.center x) := by
  rw [encloses,sub_self,abs_zero]
  exact div_nonneg (Nat.cast_nonneg _) base_pos.le

end Output

end Seven

end ThreeBody

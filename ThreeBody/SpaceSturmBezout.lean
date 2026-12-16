module

public import ThreeBody.SpaceSturmAsk

/-! # An executable Euclidean certificate over rational coefficients. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

/-- Extended Euclidean output. The last row is a common divisor. -/
structure Bez where
  a : Row
  b : Row
  d : Row

structure Cert (p q : Row) (v : Bez) : Prop where
  linear : realize v.a * realize p + realize v.b * realize q = realize v.d
  source : realize v.d ∣ realize p
  target : realize v.d ∣ realize q

def damp (r : Row) := if trim r=[] then (1:ℚ) else |tip (trim r)|⁻¹

lemma damp_pos (r : Row) : (0:ℝ)<damp r := by
  unfold damp
  split
  · simp
  rename_i h
  have hr := mt (trim_iff _).mpr h
  rw [Rat.cast_inv,Rat.cast_abs,lead_trim]
  exact inv_pos.mpr (abs_pos.mpr (leadingCoeff_ne_zero.mpr hr))

lemma damp_ok (r : Row) : realize (reduce r)=C (damp r:ℝ)*realize r := by
  rw [reduce,trim_ok,times_ok,damp]
  split
  · rename_i h
    rw [(trim_iff _).mp h,mul_zero,mul_zero]
  rfl

def restore (u r : Row) (v : Bez) : Bez :=
  let a := times (damp r) v.b
  ⟨a,minus v.a (product u a),v.d⟩

variable {p q r u : Row} {v : Bez}

lemma restore_ok (h : realize q*realize u+realize r=realize p) (j : Cert q (reduce r) v) :
    Cert p q (restore u r v) := by
  obtain ⟨hj,hq,hr⟩ := j
  rw [damp_ok] at hj hr
  refine ⟨?_,?_,hq⟩
  · dsimp only [restore]
    rw [minus_ok,product_ok,times_ok,←h,←hj]
    ring
  change realize v.d ∣ realize p
  rw [←h]
  apply dvd_add (dvd_mul_of_dvd_left hq _)
  have ht := (damp_pos r).ne'
  have he : C (damp r:ℝ)⁻¹*(C (damp r:ℝ)*realize r)=realize r := by
    rw [←mul_assoc,←map_mul,inv_mul_cancel₀ ht,map_one,one_mul]
  exact he ▸ dvd_mul_of_dvd_right hr (C (damp r:ℝ)⁻¹)

def combination : ℕ → Row → Row → Bez
  | 0,p,_ => ⟨[1],[],p⟩
  | n+1,p,q =>
    if trim q=[] then ⟨[1],[],p⟩
    else
      let parts := qr p q
      restore parts.1 parts.2 (combination n q (reduce parts.2))

lemma identity_cert (h : realize q=0) : Cert p q ⟨[1],[],p⟩ := by
  constructor <;> simp [realize,h]

theorem combination_ok (n : ℕ) (p q : Row) (h : (trim q).length≤n) :
    Cert p q (combination n p q) := by
  induction n generalizing p q with
  | zero =>
    rw [combination]
    exact identity_cert ((trim_iff q).mp (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)))
  | succ n ih =>
    rw [combination]
    split
    · exact identity_cert ((trim_iff q).mp ‹_›)
    rename_i he
    have hq := mt (trim_iff _).mpr he
    apply restore_ok (divide_ok hq (le_refl (trim p).length)).2
    apply ih
    rw [trim_reduced]
    exact Nat.le_of_lt_succ ((degree_rem p hq).trans_le h)

end Row

end ThreeBody.Space.RootSigns

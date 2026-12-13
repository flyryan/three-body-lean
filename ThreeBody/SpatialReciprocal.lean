module

public import ThreeBody.SpatialEndpoints

/-! # A reciprocal with a finite precision search for a positive denominator -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def Positive (v : Name) := ∃ n, 0 < lower (v n)

variable {v : Name} {x : ℝ}

lemma Rep.positive_iff (h : Rep v x) : Positive v ↔ 0 < x := by
  constructor
  · rintro ⟨n,hn⟩
    exact ((read_pos_iff n _).mpr hn).trans_le (h.holds n).left
  exact fun hx => (h.positive hx).exists

lemma higher {v : Number} (h : Positive v.data) (n : ℕ) :
    ∃ j, 0 < lower (v.data (n+j)) := by
  obtain ⟨x,hx⟩ := v.valid
  obtain ⟨k,hk,hle⟩ := ((hx.positive (hx.positive_iff.mp h)).and (eventually_ge_atTop n)).exists
  exact ⟨k-n,by rwa [Nat.add_sub_of_le hle]⟩

def safeLevel (v : Number) (h : Positive v.data) (n : ℕ) := n + Nat.find (higher h n)

lemma safe_top (v : Number) (h : Positive v.data) : Tendsto (safeLevel v h) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun _ => Nat.le_add_right _ _) tendsto_id

def quotient (n m : ℕ) (z : ℤ) : ℤ := den (n+m) / z

lemma quotient_bounds (n m : ℕ) {z : ℤ} (hz : 0 < z) :
    read n (quotient n m z) ≤ (read m z)⁻¹ ∧
      (read m z)⁻¹ < read n (quotient n m z) + gap n := by
  have hb := (read_pos_iff m _).mpr hz
  have h₁ := read_mono (n+m) (Int.ediv_mul_le (den (n+m)) hz.ne')
  have h₂ : read (n+m) (den (n+m)) < read (n+m) ((quotient n m z+1)*z) :=
    mul_lt_mul_of_pos_right (by
      exact_mod_cast Int.lt_ediv_add_one_mul_self (den (n+m)) hz) (gap_pos _)
  rw [read_mul,read_den] at h₁
  rw [read_den,read_mul,read_add,read_one] at h₂
  rw [←one_div]
  exact ⟨(le_div_iff₀ hb).mpr h₁,(div_lt_iff₀ hb).mpr h₂⟩

def reciprocal (v : Number) (h : Positive v.data) : Name := fun n =>
  let m := safeLevel v h n
  let a := v.data m
  span (quotient n m (upper a)) (quotient n m (lower a)+1)

theorem Rep.reciprocal {p : Number} (hp : Rep p.data x) (h : Positive p.data) :
    Rep (Enclosures.reciprocal p h) x⁻¹ := by
  have hx := hp.positive_iff.mp h
  have hl := (hp.right.inv₀ hx.ne').comp (safe_top p h)
  have hu := (hp.left.inv₀ hx.ne').comp (safe_top p h)
  have he (n : ℕ) : 0 < lower (p.data (safeLevel p h n)) := Nat.find_spec (higher h n)
  have l := hl.sub gap_zero
  have u := hu.add gap_zero
  rw [sub_zero] at l
  rw [add_zero] at u
  apply centered_span l u
  · intro n
    have ht := (hp.holds (safeLevel p h n)).right
    obtain ⟨a,b⟩ := quotient_bounds n _ ((read_pos_iff _ _).mp (hx.trans_le ht))
    exact ⟨sub_le_iff_le_add.mpr b.le,a.trans (inv_anti₀ hx ht)⟩
  intro n
  rw [read_add,read_one]
  obtain ⟨a,b⟩ := quotient_bounds n _ (he n)
  have ht := (hp.holds (safeLevel p h n)).left
  exact ⟨(inv_anti₀ ((read_pos_iff _ _).mpr (he n)) ht).trans b.le,add_le_add a le_rfl⟩

def Number.inverse (p : Number) (h : Positive p.data) : Number where
  data := reciprocal p h
  valid := by
    obtain ⟨x,hx⟩ := p.valid
    exact ⟨x⁻¹,hx.reciprocal h⟩

end ThreeBody.Space.Enclosures

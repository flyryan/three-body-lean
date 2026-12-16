module

public import ThreeBody.SpatialCriticalPolynomial

/-! # Reduction of quotients with nonvanishing denominators -/
@[expose] public section
noncomputable section
open Polynomial
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity
namespace Mod71
open Place.Strip

variable {S K F : Type} [CommRing S] [Field K] [Field F]
variable {ι : S →+* K} {ρ : S →+* F} {x y : K} {u v : F}

/-- The same fraction, with denominator allowed to reduce to any nonzero
element, represents x in the original field and u in the residue field. -/
def Reduces (ι : S →+* K) (ρ : S →+* F) (x : K) (u : F) : Prop :=
  ∃ a b : S, ρ b≠0 ∧ ι b * x = ι a ∧ ρ b * u = ρ a

namespace Reduces

theorem integer (ι : S →+* K) (ρ : S →+* F) (a : ℤ) :
    Reduces ι ρ (a:K) (a:F) :=
  ⟨(a:S),1,by simp,by simp,by simp⟩

lemma zero (ι : S →+* K) (ρ : S →+* F) : Reduces ι ρ 0 0 :=
  ⟨0,1,by simp,by simp,by simp⟩

lemma add (h : Reduces ι ρ x u) (g : Reduces ι ρ y v) :
    Reduces ι ρ (x+y) (u+v) := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  obtain ⟨c,d,hd,hy,hv⟩ := g
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,←hx,←hy];ring
  rw [map_mul,map_add,map_mul,map_mul,←hu,←hv];ring

lemma mul (h : Reduces ι ρ x u) (g : Reduces ι ρ y v) :
    Reduces ι ρ (x*y) (u*v) := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  obtain ⟨c,d,hd,hy,hv⟩ := g
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,←hx,←hy];ring
  rw [map_mul,map_mul,←hu,←hv];ring

lemma zero_right (h : Reduces ι ρ 0 u) (hi : Function.Injective ι) : u=0 := by
  obtain ⟨a,b,hb,hx,hu⟩ := h
  have ha : a=0 := hi (by rw [←hx,mul_zero,map_zero])
  rw [ha,map_zero] at hu
  exact (mul_eq_zero.mp hu).resolve_left hb

lemma unique (h : Reduces ι ρ x u) (g : Reduces ι ρ x v) (hi : Function.Injective ι) :
    u=v := by
  have hh := h.add ((integer ι ρ (-1)).mul g)
  simp only [Int.cast_neg,Int.cast_one,neg_one_mul,add_neg_cancel] at hh
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg];exact hh.zero_right hi)

lemma row (h : Reduces ι ρ x u) (l : Row) :
    Reduces ι ρ (Place.Strip.evaluate x l) (Place.Strip.evaluate u l) := by
  induction l with
  | nil => exact zero _ _
  | cons a l ih =>
    rw [Place.Strip.evaluate,Place.Strip.evaluate]
    exact (integer _ _ _).add (h.mul ih)

end Reduces

end Mod71
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution.Rarity

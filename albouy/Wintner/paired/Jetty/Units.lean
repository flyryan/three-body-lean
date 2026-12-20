module

public import Jetty.Bending

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
namespace Spot
variable (P:Spot Ω w)

lemma factors {x y v:ℝ} (a:Ray A (2/3) x) (k:Ray K 1 y) (l:Ray B 1 v) :
    ∃ c d e:Ω,Clear P (first A K B) c ∧ Clear P (boost A K B) d ∧ Clear P (1+2*(B-A)) e := by
  obtain ⟨_,g,_⟩:=P.gap_clear a k
  have i:=P.ray a
  have j:=P.ray k
  have q:=(P.ray l).sub i
  have r:=(g.mul q).sub (i.pow 2)
  have y:=((((g.sub ((i.pow 2).scale 9)).add ((j.pow 2).scale 6)).add
    (g.mul ((Clear.nat P 2).sub (i.scale 2)))).add r)
  have z:=(Clear.one P).add (q.scale 2)
  simp only [Nat.cast_ofNat] at y z
  exact ⟨_,_,_,r,y,z⟩

end Spot

namespace Pole

lemma nonzero [CharZero Ω] {n:ℕ} (p:Pole P n A y) (r:0<n) (l:y≠0) :
    ∃ v:Ω,Pole P (n+2) (δ A) v ∧ v≠0 :=
  ⟨_,p.smooth,mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast r.ne'))
    P.mark_ne) l⟩

lemma zero_of_rise [CharZero Ω] {n:ℕ} (p:Pole P n A y) (r:0<n)
    (d:Pole P (n+2) (δ A) 0) : y=0 := by
  by_contra h
  obtain ⟨_,b,e⟩:=p.nonzero r h
  exact e (b.unique d)

lemma two {n:ℕ} (p:Pole P n A y) : Pole P n (2*A) (2*y) := by
  simpa only [Nat.cast_ofNat] using p.times (Clear.nat P 2)

end Pole

end Jetty

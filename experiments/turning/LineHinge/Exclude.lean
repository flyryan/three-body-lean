module

public import LineHinge.Slopes

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LineFold
open LineChart (Frame)
open Tangent

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame} {t h l : ℝ}

/-- The only candidate at a pole of the mass parameter has a
nonsingular real divided difference there. The central rate has to
vanish identically, whereas a true reciprocal is never zero. -/
lemma no_vertical (n : Close A G) (d : G.v=G.u+2)
    (p : Red A t 1) (q : Red A l 0) (nz : l≠0)
    (z : FitsAll (draft G false t 1 l)) : False := by
  have j:=n.difference (moving p Red.one) (fixed firstSite) (fixed q)
  have s:=n.difference (fixed Red.one) (fixed firstSite) (moving q Red.zero)
  obtain ⟨a,b,ra,rb,e,f⟩:=slopes j first_slope
  obtain ⟨c,r,rc,rr,g,k⟩:=slopes s second_slope
  have det:=red_ne ((ra.mul rr).sub (rb.mul rc)) nonsingular
  have y:=Signed.parity d
  obtain ⟨u,v⟩:=checking z
  apply mul_ne_zero nz det
  linear_combination b*(e+g-u+y.sixth)-a*(f+k-v+y.short_eq)

theorem forbid (n : Close A G) (d : G.v=G.u+2)
    (w : ray G false t h) (a : t∈A) : False := by
  obtain ⟨v,p⟩:=Over.iff.mpr a
  by_cases z:h∈A
  · obtain ⟨x,q⟩:=Over.iff.mpr z
    have r:=w 1 one_ne_zero
    rw [one_mul] at r
    exact finite_case n d p q r
  obtain ⟨u,q⟩:=outside z
  have r:=w h⁻¹ (inv_ne_zero u)
  rw [inv_mul_cancel₀ u] at r
  have f:=pole_root (pass r (n.over p Over.one q))
  subst v
  exact no_vertical n d (by simpa only [Red,map_one] using p)
    (by simpa only [Red,map_zero] using q) (inv_ne_zero u) r

end

end LineHinge

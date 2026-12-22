import ContactCodeTable

/-! All integer cancellations and the resulting field identity. -/
namespace Three.ContactCode
noncomputable section
open Polynomial
variable {K : Type} [Field K] [CharZero K] {y : K} {B : ℤ}
  {D : K → K} {a : Coeff} {r : Line} {v : ℕ → K} {rs : List Row} {n : ℕ}


open _root_.Three.ContactCode.Frame
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem nonzero : digits base w0≠0 := by decide +kernel

theorem checked : (List.range 82).all (accepted base certificate)=true := by
  decide +kernel

theorem columns (j : ℕ) (h : j<82) : accepted base certificate j=true :=
  List.all_eq_true.mp checked j (List.mem_range.mpr h)

theorem identity (d : Law D) (t : D y≠0)
    (w : valid y v 82 equations) : v 7=(y+1)*v 27 := by
  have e := eliminate d t nonzero (r:=a0) (v:=v) columns w
  simp only [read,dot,a0,evalAt,Int.cast_neg,Int.cast_one,mul_zero,add_zero,
    zero_mul,zero_add,mul_one] at e
  linear_combination -e

end
end Three.ContactCode

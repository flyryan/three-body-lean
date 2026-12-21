module

public import LineAdapt.Products

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


/-- Moments of slopes relative to the columns X,dT,dPW. -/
def normal (b : Start ℝ) (d : ℝ) (i j : ℕ) : Row ℝ :=
  let w:=d^(i+j)*b.P^j
  triple (b.raw i j .first*w) (b.raw i j .second*w/d) (b.raw i j .third*w/(d*b.P))

/-- The table before replacing dT by the actual pitch Y. -/
structure Ready (b : Start ℝ) (p d : ℝ) (s : Data) : Prop where
  active : b.P≠0
  nonzero : d≠0
  order5 : 2*p*b.P+d*b.K=0
  slope : s.slope=0
  pitch : s.pitch=p
  rate : s.rate=b.rate
  start : LineRibbon.direct s 0 0=triple (-b.rate) 0 0
  actual : ∀ i j, 0< i+j → LineRibbon.direct s i j=normal b d i j

variable {b : Start ℝ} {p d : ℝ} {s : Data}
namespace Ready

lemma third (h : Ready b p d s) (q : ℝ) (i j : ℕ) (w : 0< i+j) :
    (sheet b p d q).axis i j .third=gain (sheet b p d q) (i+j)*normal b d i j .third := by
  have z:=h.active
  have a:=h.nonzero
  simp only [Bench.axis,show ¬i+j=0 by omega,↓reduceIte,sheet,Start.bench,triple,
    times_eq,normal,Bench.P,gain]
  rw [← Start.P]
  by_cases v:j=0
  · subst j
    simp only [add_zero,pow_zero,mul_one,↓reduceIte]
    split
    next e =>
      subst i
      norm_num
      rw [← Start.P]
      field_simp
    next e =>
      split
      next l =>
        subst i
        norm_num
        rw [← Start.K]
        field_simp
        linear_combination -h.order5
      next l =>
        rw [ite_eq_left (show 3≤ i by omega)]
        have k : d^i=d^(i-1)*d:=by
          simpa only [Nat.sub_add_cancel (show 1≤ i by omega)] using pow_succ d (i-1)
        rw [k]
        field_simp
  rw [ite_eq_right v]
  have y : b.P^j=b.P^(j-1)*b.P:=by
    simpa only [Nat.sub_add_cancel (show 1≤j by omega)] using pow_succ b.P (j-1)
  have l : d^(i+j)=d^(i+j-1)*d:=by
    simpa only [Nat.sub_add_cancel (show 1≤ i+j by omega)] using pow_succ d (i+j-1)
  rw [y,l]
  field_simp

lemma base (h : Ready b p d s) (q : ℝ) : Base (sheet b p d q) s := by
  intro i j c
  by_cases e:i+j=0
  · obtain rfl : i=0:=by omega
    obtain rfl : j=0:=by omega
    rw [h.start]
    simp only [Bench.axis,sheet,Start.bench,gain]
    norm_num
  have w : 0< i+j:=by omega
  rw [h.actual i j w]
  have y : d^(i+j)=d^(i+j-1)*d:=by
    simpa only [Nat.sub_add_cancel (show 1≤ i+j by omega)] using pow_succ d (i+j-1)
  have a:=h.nonzero
  cases c with
  | third => exact h.third q i j w
  | first =>
    simp only [Bench.axis,e,↓reduceIte,sheet,Start.bench,triple,times_eq,normal,Bench.P,gain,Start.P]
    rw [y]
    ring
  | second =>
    simp only [Bench.axis,e,↓reduceIte,sheet,Start.bench,triple,times_eq,normal,Bench.P,gain,Start.P]
    rw [y]
    field_simp

end Ready

end

end LineAdapt

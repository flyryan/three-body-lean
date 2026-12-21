module

public import LineAdapt.Low

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


variable {b : Start ℝ} {p d : ℝ} {s : Data} {x : Positions}

namespace Ready

variable (h : Ready b p d s)
include h

lemma entry : Entry ((turn b p d).onData s) where
  pitch:=rfl
  slope:=rfl
  axis:=by rw [h.full,zero];exact congrArg (fun k : ℝ=>triple (-k) 0 0) h.rate.symm
  side:=by rw [h.full,first]
  level:=by rw [h.full,pureThird]

lemma rotated (w : Law s x) :
    Law ((turn b p d).onData s) ((turn b p d).act x) :=
  Switch.keep _ w h.pitch h.slope

lemma sixth (w : Law s x) (a : s.a≠0) (c : s.wide≠0) :
    p*b.pivot Int.cast=d*b.numerator Int.cast := by
  let z:=(turn b p d).onData s
  have y:=use6 h.entry (h.rotated w) a c (one_mul z.wide)
  have k (r : Data) :
      weigh 1 (LineRibbon.lift r 1) 0 h6 =
      -(35:ℝ)*LineRibbon.direct r 2 0 .second+24*LineRibbon.direct r 1 1 .third := by
    norm_num [weigh,h6,LineRibbon.lift,wrap,assign,fetch]
  rw [k,h.full,pureSecond,both] at y
  unfold Start.pivot Start.numerator
  simp only [Int.cast_ofNat]
  linear_combination y

lemma all (w : Law s x) (a : s.a≠0) (c : s.wide≠0)
    (q : ℝ) (e : q≠0) : Rules Int.cast (sheet b p d q) := by
  rw [rules _ rfl,Bench.value,h.record]
  have k : (sheet b p d q).rate=((turn b p d).onData s).rate:=h.rate.symm
  rw [k]
  exact eliminate h.entry (h.rotated w) a c q e

end Ready

theorem sufficient (z : ∀ d:ℝ,d≠0 → ∃ (p:ℝ) (s : Data) (x : Positions),
    Ready b p d s ∧ Law s x ∧ s.a≠0 ∧ s.wide≠0) : FitsAll b := by
  constructor
  · obtain ⟨_,_,_,h,_⟩:=z 1 one_ne_zero
    exact h.active
  intro d u
  obtain ⟨p,_,_,h,w,a,c⟩:=z d u
  exact ⟨p,h.order5,h.sixth w a c,h.all w a c⟩

end

end LineAdapt

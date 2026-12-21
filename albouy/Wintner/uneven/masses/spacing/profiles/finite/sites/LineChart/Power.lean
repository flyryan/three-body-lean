module

public import LineChart.Raw

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


namespace Frame

variable (F : Frame)
variable {ι : Type} {a : Axis ι} {t : ι→ℝ} {n k : ℕ}

def edgeOut (s : ℝ) (n k : ℕ) := F.out s (F.raw s n k)

lemma small_lead (h : Small a 1 t) (l : 0<n+k) :
    Small a (n+1) (fun z=> Axes.lead (F.raw (t z) n k)) := by
  have p:=F.small_front h l 1 (by decide)
  have q:=F.small_front h l 0 (by decide)
  refine ((p.sub q).scale (1/2)).congr ?_
  intro z
  unfold Axes.lead
  ring

lemma small_low (h : Small a 1 t) (l : 0<n+k) :
    Small a (n+1) (fun z=> F.low (F.raw (t z) n k)) :=
  ((F.small_front h l 2 (by decide)).sub (F.small_front h l 0 (by decide))).sub
    ((F.small_lead h l).scale F.u)

lemma small_out (h : Small a 1 t) (l : 0<n+k) :
    Small a (n+2) (fun z=> F.edgeOut (t z) n k) := by
  have p:=((F.small_raw h n k 3).sub (F.small_raw h n k 0)).sub
    (((F.small_lead h l).up (m:=n+2) (by omega)).scale F.v)
  exact p.sub ((h.mul (F.small_low h l)).up (by omega))

def D (s : ℝ) := s*(s-F.bit)*(s-F.tip)
def quotient (s : ℝ) (n : ℕ) := F.edgeOut s n 0/F.D s
def c (s : ℝ) := -F.quotient s 2

lemma small_D (h : Small a 1 t) : Small a 3 (fun z=> F.D (t z)) :=
  (h.mul (h.sub (Small.const _ _ _))).mul (h.sub (Small.const _ _ _))

lemma bit_positive : 0<F.bit := by
  have:=F.first
  have:=F.last
  exact div_pos (by linarith) (by linarith)

lemma bit_lt : F.bit<F.tip := by
  have:=F.first
  have:=F.last
  unfold bit tip
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma tip_positive : 0<F.tip := F.bit_positive.trans F.bit_lt

lemma roots (n : ℕ) :
    F.edgeOut 0 n 0=0 ∧ F.edgeOut F.bit n 0=0 ∧ F.edgeOut F.tip n 0=0 := by
  simp only [edgeOut,raw_zero,F.omit2.vanish,F.omit1.vanish,F.omit0.vanish,and_self]

lemma defined (s : ℝ) (e : ∀ j, F.N s j≠0) : F.D s≠0 :=
  mul_ne_zero (mul_ne_zero (fun r=>e 2 (r ▸ F.omit2.missing))
    (sub_ne_zero.mpr (fun r=>e 1 (r ▸ F.omit1.missing))))
    (sub_ne_zero.mpr (fun r=>e 0 (r ▸ F.omit0.missing)))

end Frame

end

end LineChart

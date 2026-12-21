module

public import LineChart.Missing

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! Bounds on the four masses. The last mass loses the top power.
This is the cancellation at the direction at infinity. -/

namespace Frame

variable (F : Frame)

def q0 (m : List4 ℝ) := F.high (Strait.moment m F.X (Y 0) 1)
def q1 (m : List4 ℝ) :=
  F.high (Strait.moment m F.X W 1) - F.low (Strait.moment m F.X (Y 0) 1)
def q2 (m : List4 ℝ) := -F.low (Strait.moment m F.X W 1)

lemma y_split (t : ℝ) (i : Label) : Y t i=Y 0 i+t*W i := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> simp [Y,W,EqualStep.shape]

lemma split_moment (m : List4 ℝ) (t : ℝ) :
    Strait.moment m F.X (Y t) 1 = fun i =>
      Strait.moment m F.X (Y 0) 1 i+t*Strait.moment m F.X W 1 i := by
  funext i
  simp only [Strait.moment,Strait.mean,pow_one,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  simp only [Beam.rel,y_split t]
  ring

lemma first_form (m : List4 ℝ) (t : ℝ) :
    F.firstTest m t=F.q0 m+t*F.q1 m+t^2*F.q2 m := by
  rw [firstTest,F.split_moment]
  simp only [out,low,high,q0,q1,q2,Axes.rest,Axes.lead]
  ring

lemma w_vanish (i : Label) (h : i≠3) : W i=0 := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;> simp_all [W,EqualStep.shape]

lemma at_infinity (m : List4 ℝ) (e : m 3 = 0) : F.q2 m=0 := by
  have z (i : Label) (h : i≠3) : Strait.moment m F.X W 1 i=0 := by
    unfold Strait.moment Strait.mean
    apply sum_eq_zero
    intro j _
    by_cases c : j=3
    · simp [c,Strait.pull,e]
    simp [Beam.rel,w_vanish i h,w_vanish j c]
  simp [q2,low,Axes.rest,Axes.lead,z 0 (by decide),z 1 (by decide),z 2 (by decide)]

variable {ι : Type} {a : Axis ι} {t : ι→ℝ}

lemma small_first (m : List4 ℝ) (h : Small a 1 t) :
    Small a 2 (fun i=>F.firstTest m (t i)) := by
  have k:=((Small.const a (F.q0 m) 1).add (h.scale (F.q1 m))).up (m:=2) (by decide)
  refine (k.add ((h.pow 2).scale (F.q2 m))).congr ?_
  intro i
  rw [F.first_form]
  ring

lemma small_L (h : Small a 1 t) : Small a 2 (fun i=>F.L (t i)) := F.small_first F.B h

lemma minor (s : ℝ) (j : Label) :
    F.N s j=F.firstTest (fun i=>F.C j*F.B i+(-F.B j)*F.C i) s := by
  rw [F.first_linear]
  unfold N H L
  ring

lemma small_N (h : Small a 1 t) (j : Label) : Small a 2 (fun i=>F.N (t i) j) :=
  (F.small_first _ h).congr fun i=>(F.minor (t i) j).symm

lemma small_last (h : Small a 1 t) : Small a 1 (fun i=>F.N (t i) 3) := by
  let m:=fun i=>F.C 3*F.B i+(-F.B 3)*F.C i
  have z:=F.at_infinity m (by dsimp [m];ring)
  refine ((Small.const a (F.q0 m) 1).add (h.scale (F.q1 m))).congr ?_
  intro i
  rw [F.minor]
  change _=F.firstTest m _
  rw [F.first_form,z]
  ring

end Frame

end

end LineChart

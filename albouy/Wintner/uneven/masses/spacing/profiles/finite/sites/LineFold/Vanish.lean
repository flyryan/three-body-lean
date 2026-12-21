module

public import LineFold.Direct

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


open Four (Label)
open LineChart (List4 Frame)
open Finset

variable (G : Frame)

theorem clear_at {i : Label} {t a b : ℝ} (o : G.Omit t i a b) : clear G false t := by
  intro n
  have r:=o.vanish n
  unfold Frame.N Frame.H Frame.L Frame.firstTest Strait.moment at r
  rw [Frame.mean_linear, Frame.out_linear] at r
  simp only [polar,Start.P,raw_linear,third,Bool.false_eq_true,↓reduceIte,one_mul,
    zero_mul,zero_add,add_zero]
  change G.out t (Strait.moment G.B G.X (LineChart.Y t) 1) *
    G.out t (Strait.moment G.C G.X (LineChart.Y t) n) -
    G.out t (Strait.moment G.C G.X (LineChart.Y t) 1) *
    G.out t (Strait.moment G.B G.X (LineChart.Y t) n) = 0
  unfold Strait.moment
  linear_combination r

/-- At the other chart origin only the mass on the last site
can influence this coordinate for positive orders. -/
def response (i : ℕ) (m : List4 ℝ) :=
  G.low (Strait.moment m G.X LineChart.W i)

lemma response_add (i : ℕ) (r s : ℝ) :
    response G i (fun j=> r*G.B j+s*G.C j) =
    r*response G i G.B+s*response G i G.C := by
  simp only [response,Strait.moment,Frame.mean_linear,Frame.low,LineBasis.Axes.rest,
    LineBasis.Axes.lead]
  ring

lemma response_zero {l : ℝ} {m : List4 ℝ} (k : Balanced m G.u G.v l) (z : m 3=0)
    (i : ℕ) : response G i m=0 := by
  cases i with
  | zero =>
    have h : Strait.moment m G.X LineChart.W 0=LineGuard.pull G.u G.v m := by
      funext j
      simp only [Strait.moment,Strait.mean,Frame.X,pow_zero,mul_one]
      rfl
    unfold response
    rw [h]
    have a:=k 1
    have b:=k 2
    simp only [sites,Matrix.cons_val] at a b
    unfold Frame.low LineBasis.Axes.rest LineBasis.Axes.lead
    linear_combination b - G.u/2*a
  | succ i =>
    have y (k : Label) (e : k≠3) : LineChart.W k=0 := by
      rcases LinePencil.labels k with rfl|rfl|rfl|rfl <;> first | rfl | contradiction
    have w (k : Label) (e : k≠3) :
        Strait.moment m G.X LineChart.W (i+1) k=0 := by
      unfold Strait.moment Strait.mean
      apply sum_eq_zero
      intro j _
      by_cases h:j=3
      · simp [h,Strait.pull,z]
      simp [Beam.rel,y k e,y j h]
    simp only [response,Frame.low,LineBasis.Axes.rest,LineBasis.Axes.lead,
      w 0 (by decide),w 1 (by decide),w 2 (by decide)]
    ring

theorem clear_top : clear G true 0 := by
  have e : response G 1 G.C*G.B 3+(-response G 1 G.B)*G.C 3=0 := by
    have k:=response_zero G (G.central (G.C 3) (-G.B 3)) (by ring) 1
    rw [response_add] at k
    linear_combination -k
  intro i
  have w:=response_zero G (G.central _ _) e i
  rw [response_add] at w
  simp only [polar,Start.P,raw_linear,third,↓reduceIte,one_mul,zero_mul,zero_add,add_zero,zero_sub]
  change (-response G 1 G.B)*(-response G i G.C)-(-response G 1 G.C)*(-response G i G.B)=0
  linear_combination -w

end

end LineFold

module

public import LinePivot.Division

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

namespace Frame.Paired
variable {F : Frame} {ι : Type} {a : Axis ι} {t m : ι→ℝ}
variable (z : Track a t m) (h : ∀ i,F.Good (t i) (m i))
include z

lemma pivot_rate : Grade a 1 0 (fun i=>(h i).pivot.rate) := by
  refine (z.mono F.L 1 (F.small_L z.horizontal) (by decide) (by decide)).congr ?_
  intro i
  rw [pow_one]
  rfl

lemma pivot_first {n k : ℕ} (l : 0<n+k) :
    Grade a (1+n+3*k) 0 (fun i=>(h i).pivot.sample n k .first) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow k).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_lead z.horizontal l)
  refine (z.mono (fun s=>F.c s^k*F.D s^k*Axes.lead (F.raw s n k)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).low_first n k).symm

lemma pivot_second {n k : ℕ} (l : 0<n+k) :
    Grade a (1+n+3*k) 1 (fun i=>(h i).pivot.sample n k .second) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow k).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_low z.horizontal l)
  refine (z.mono (fun s=>F.c s^k*F.D s^k*F.low (F.raw s n k)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).low_second n k).symm

lemma pivot_cross (n k : ℕ) :
    Grade a (1+n+3*(k+1)) 3 (fun i=>(h i).pivot.sample n (k+1) .third) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow k).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_out z.horizontal (n:=n) (k:=k+1) (by omega))
  refine (z.mono (fun s=>F.c s^k*F.D s^k*F.edgeOut s n (k+1)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).low_cross n k).symm

lemma pivot_pure (p : F.Paired) (n : ℕ) :
    Grade a (1+(n+3)+3*0) 3 (fun i=>(h i).pivot.sample (n+3) 0 .third) := by
  refine (z.mono (fun s=>F.quotient s (n+3)/F.c s) 0
    (p.pure z h n) (by omega) (by omega)).congr ?_
  intro i
  rw [pow_zero,one_mul,(h i).low_pure]

end Frame.Paired

end

end LineChart

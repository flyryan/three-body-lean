module

public import LineChart.Coordinates

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! Vary the direction or the multiplier while holding the other
one fixed. The domain need not contain the excluded directions. -/
open LineJet

structure Track {ι : Type} (a : Axis ι) (t m : ι→ℝ) : Prop where
  horizontal : Small a 1 t
  vertical : Small a 1 m
  step : (a.step=2 ∧ ∃ b, ∀ z, m z=b) ∨ (a.step=1 ∧ ∃ b, ∀ z,t z=b)

namespace Track
variable {ι : Type} {a : Axis ι} {t m : ι→ℝ}

lemma direction (t : ι→ℝ) (b : ℝ) : Track ⟨t,2⟩ t (fun _=>b) :=
  ⟨Small.linear _,Small.const _ _ _,Or.inl ⟨rfl,b,fun _=>rfl⟩⟩

lemma scalar (m : ι→ℝ) (b : ℝ) : Track ⟨m,1⟩ (fun _=>b) m :=
  ⟨Small.const _ _ _,Small.linear _,Or.inr ⟨rfl,b,fun _=>rfl⟩⟩

lemma mono (z : Track a t m) (g : ℝ→ℝ) {n k d : ℕ} (e : ℕ)
    (w : Small a d (fun i=>g (t i))) (v : d+2*k ≤ 2*n) (u : e+k ≤ n) :
    Grade a n k (fun i=>m i^e*g (t i)) := by
  refine ⟨?_,by omega⟩
  rcases z.step with ⟨r,b,h⟩|⟨r,b,h⟩
  · refine ((w.scale (b^e)).up (by rw [r];omega)).congr ?_
    intro i
    rw [h]
  · refine (((z.vertical.pow e).scale (g b)).up (by rw [r];omega)).congr ?_
    intro i
    rw [h,mul_comm]

end Track

namespace Frame
variable {F : Frame} {ι : Type} {a : Axis ι} {t m : ι→ℝ}
variable (z : Track a t m) (h : ∀ i,F.Good (t i) (m i))
include z

lemma order_rate : Grade a 1 0 (fun i=>(h i).axes.rate) := by
  refine (z.mono F.L 1 (F.small_L z.horizontal) (by decide) (by decide)).congr ?_
  intro i
  rw [pow_one]
  rfl

lemma order_first {n k : ℕ} (l : 0<n+k) :
    Grade a (1+n+3*k) 0 (fun i=>(h i).axes.sample n k .first) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow (n+3*k)).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_lead z.horizontal l)
  refine (z.mono (fun s=>F.c s^(n+3*k)*F.D s^k*Axes.lead (F.raw s n k)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).one n k).symm

lemma order_second {n k : ℕ} (l : 0<n+k) :
    Grade a (1+n+3*k) 1 (fun i=>(h i).axes.sample n k .second) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow (n+3*k-1)).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_low z.horizontal l)
  refine (z.mono (fun s=>F.c s^(n+3*k-1)*F.D s^k*F.low (F.raw s n k)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).two n k l).symm

lemma order_cross (n k : ℕ) :
    Grade a (1+n+3*(k+1)) 3 (fun i=>(h i).axes.sample n (k+1) .third) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=((b.pow (n+3*k)).mul ((F.small_D z.horizontal).pow k)).mul
    (F.small_out z.horizontal (n:=n) (k:=k+1) (by omega))
  refine (z.mono (fun s=>F.c s^(n+3*k)*F.D s^k*F.edgeOut s n (k+1)) (k+1)
    p (by omega) (by omega)).congr fun i=>((h i).cross n k).symm

lemma order_pure (n : ℕ) :
    Grade a (1+(n+3)+3*0) 3 (fun i=>(h i).axes.sample (n+3) 0 .third) := by
  have b:=F.small_c z.horizontal fun i=>(h i).node
  have p:=(b.pow n).mul
    (F.small_quotient z.horizontal (fun i=>(h i).node) (n:=n+3) (by omega))
  refine (z.mono (fun s=>F.c s^n*F.quotient s (n+3)) 0
    p (by omega) (by omega)).congr fun i=>((h i).pure n).symm

end Frame

end

end LineChart

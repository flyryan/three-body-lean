module

public import LineFibre.Shear
public import LineFibre.Sixteen

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


variable {m : Col} {u v l δ t p a g : ℝ}
local notation "X₀" => sites u v
local notation "M₀" => gravity m X₀


def Eligible (m : Col) (u v : ℝ) (e : ℝ×ℝ) : Prop :=
  LineGuard.bend (sites u v) (shape e.1 e.2) (gravity m (sites u v))≠0

def TiltOf (m : Col) (u v : ℝ) (e : ℝ×ℝ) :=
  LineZero.pitch m (sites u v) (shape e.1 e.2)

def Piece (m : Col) (u v l : ℝ) (e : ℝ×ℝ) (S : Finset (ℝ×ℝ)) : Prop :=
  Eligible m u v e → ∀ a g, Family m u v l a 0 e.1 e.2 (TiltOf m u v e) g →
    scalesOf a l g∈S

theorem widths (s : 2<u) (r : u<v) (d : 2≤v-u) (k : ∀ i,0<m i)
    (n : ¬LineCensus.PairedOrder m) (h : Balanced m u v l) (e : ℝ×ℝ) :
    ∃ S : Finset (ℝ×ℝ), S.card≤16 ∧ Piece m u v l e S := by
  by_cases cut : Eligible m u v e
  · let p:=TiltOf m u v e
    let T:=shape e.1 e.2
    let Y:=p • X₀ + T
    let Z:=gravity (l⁻¹ • m) X₀ Y
    have sl:=h.positive k s r
    have low : Y 0=0 := by
      simp [Y,T,sites,shape]
    have good : bracket X₀ Y Z≠0 :=
      (bend_add h.grav T p).trans_ne (mul_ne_zero (inv_ne_zero sl.ne') cut)
    let F : Frame:=⟨X₀,Y,Z,rfl,low,act_fix ..,(LineOpen.increasing s r).injective,good⟩
    have chart : Chart F (l⁻¹ • m) := by
      refine ⟨fun i=>mul_pos (inv_pos.mpr sl) (k i),weighted h.grav sl.ne',rfl,?_⟩
      change bracket X₀ Y (pair (l⁻¹ • m) X₀ Y Y) / F.det = 0
      exact div_eq_zero_iff.mpr (.inl (vanish h.grav cut))
    have goodM:=LineGram.ordered s r d (LineGram.unpaired (inv_ne_zero sl.ne') n)
      (F:=F) rfl chart
    obtain ⟨S,c,w⟩:=LinePairs.sixteen_scales firstEdge chart.data goodM
    refine ⟨S,c,?_⟩
    intro _ x g f
    obtain ⟨J,P,L,N,hJ⟩:=reduction (F:=F) rfl (p:=p) rfl sl.ne' f
    exact w _ _ (pow_ne_zero _ (inv_ne_zero (mul_ne_zero f.scale sl.ne'))) _
      hJ.dynamics (F.planar hJ.plane J)
  exact ⟨∅,by simp,fun e=>False.elim (cut e)⟩

end

end LineFibre

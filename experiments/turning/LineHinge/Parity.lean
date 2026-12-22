module

public import LineHinge.Reversal

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four (Label)
open LineChart (Frame List4)
open LineFold (draft scene)

variable {b : Start ℝ} {q : ℝ}

/-- Raw moment identities at zero rate. In the complement of the
columns X and T, use W-X/4+q T, which is even under reversal. -/
structure Parity (b : Start ℝ) (q : ℝ) : Prop where
  rate : b.rate=0
  zero : b.raw 0 0 .third=0
  pure : ∀ i, b.raw i 0 .first= -(b.raw i 0 .third)/4 ∧
    b.raw i 0 .second=q*b.raw i 0 .third
  odd : ∀ i, b.raw i 1 .third=b.raw i 0 .third/4-q*b.raw (i+1) 0 .third
  square : b.raw 0 2 .second-q*b.raw 0 2 .third=
    (b.raw 0 1 .second-q*b.raw 0 1 .third)/2 -
    2*q*(b.raw 1 1 .second-q*b.raw 1 1 .third)

namespace Signed

variable {G : Frame}

lemma null (G : Frame) : net G 0 0=fun _=>1 := by
  funext i
  simp only [net,Strait.mean,pow_zero,mul_one]
  exact force G i

lemma parity (d : G.v=G.u+2) : Parity (draft G false 1 1 0) (shift G) := by
  have same (i : ℕ) : net G i 0 3=net G i 0 0 := pure d i 0
  have same' (i : ℕ) : net G i 0 2=net G i 0 1 := pure d i 1
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rw [raw,null]
    norm_num [Diagram.project,Diagram.lead,Diagram.mid,Diagram.far,LineJet.triple,scene]
  · intro i
    rw [raw]
    simp only [Diagram.project,Diagram.lead,Diagram.mid,Diagram.far,LineJet.triple,scene,
      Bool.false_eq_true,↓reduceIte,same,same',d,shift]
    constructor <;> ring
  · intro i
    have m : net G i 1 3=net G i 0 0/2-2*shift G*net G (i+1) 0 0-net G i 1 0 :=
      mixed d i 0
    have k : net G i 1 2=net G i 0 1/2-2*shift G*net G (i+1) 0 1-net G i 1 1 :=
      mixed d i 1
    simp only [raw,Diagram.project,Diagram.lead,Diagram.mid,Diagram.far,LineJet.triple,
      scene,Bool.false_eq_true,↓reduceIte,same,same',d,m,k]
    ring
  · let f:=fun i=>net G 0 2 i-net G 0 1 i/2+2*shift G*net G 1 1 i
    have k : f 3=f 0 := double d 0
    have l : f 2=f 1 := double d 1
    simp only [f,shift] at k l
    simp only [raw,Diagram.project,Diagram.lead,Diagram.mid,Diagram.far,LineJet.triple,
      scene,Bool.false_eq_true,↓reduceIte,d,shift]
    linear_combination -((G.u-2)/4)*k + (1+(G.u-2)/4)*l

end Signed

namespace Parity
variable (a : Parity b q)
include a

lemma sixth : b.sixth Int.cast=0 := by
  simp only [Start.sixth,Start.numerator,Start.pivot,Start.U,Start.K,Start.P,Start.V,
    (a.pure 1).1,(a.pure 1).2,(a.pure 2).2,a.odd,a.zero,a.rate,Int.cast_ofNat]
  norm_num
  ring

end Parity

end

end LineHinge

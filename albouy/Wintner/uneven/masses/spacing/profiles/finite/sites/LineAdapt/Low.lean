module

public import LineAdapt.Axis
public import LineAdapt.Newton

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


def turn (b : Start ℝ) (p d : ℝ) : Switch := ⟨p,d*b.U-b.rate*p,b.V⟩

variable {b : Start ℝ} {p d : ℝ} {s : Data}

namespace Ready

lemma record (h : Ready b p d s) (q : ℝ) :
    (sheet b p d q).output=scaled q (LineRibbon.direct ((turn b p d).onData s)) :=
  output (b:=sheet b p d q) rfl (h.base q)

lemma full (h : Ready b p d s) :
    LineRibbon.direct ((turn b p d).onData s)=(sheet b p d 1).output := by
  rw [h.record]
  funext i j k
  simp only [scaled,one_mul,ite_self]

end Ready

variable (b : Start ℝ) (p d : ℝ)

lemma zero :
    (sheet b p d 1).output 0 0=triple (-b.rate) 0 0 := by
  funext c
  cases c <;>
    norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
      Bench.axis,sheet,Start.bench,triple]

lemma first :
    (sheet b p d 1).output 1 0=triple 0 0 1 := by
  funext c
  cases c <;>
    norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
      Bench.axis,Bench.alpha,Bench.V,Bench.U,sheet,Start.bench,triple,repeatMul]
  ring

lemma pureThird :
    (sheet b p d 1).output 2 0 .third=0 := by
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
      Bench.axis,sheet,Start.bench,triple]

lemma pureSecond : (sheet b p d 1).output 2 0 .second=2*p*b.V+d*b.raw 2 0 .second := by
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.V,Start.V,sheet,Start.bench,triple,repeatMul]
  ring

lemma both : (sheet b p d 1).output 1 1 .third =
    p*(b.raw 0 1 .third-b.rate-b.V)+d*(b.U+b.raw 1 1 .third) := by
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Start.V,Bench.U,Start.U,sheet,Start.bench,triple,repeatMul]
  ring

end

end LineAdapt

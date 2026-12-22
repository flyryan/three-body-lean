module

public import LineHinge.Parity

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

namespace Parity
variable {b : Start ℝ} {q : ℝ} (a : Parity b q)
include a
set_option maxHeartbeats 1200000

lemma entry23 : (b.ordinary 1 (1/2)).value 23=0 := by
  change (b.ordinary 1 (1/2)).output 0 1 .third=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2]

lemma entry31 : (b.ordinary 1 (1/2)).value 31=0 := by
  change (b.ordinary 1 (1/2)).output 2 0 .second=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,(a.pure 3).1,(a.pure 3).2,(a.pure 4).1,(a.pure 4).2]
  ring

lemma entry43 : (b.ordinary 1 (1/2)).value 43=0 := by
  change (b.ordinary 1 (1/2)).output 1 1 .third=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,(a.pure 3).1,(a.pure 3).2]
  ring

lemma entry53 : (b.ordinary 1 (1/2)).value 53=0 := by
  change (b.ordinary 1 (1/2)).output 0 2 .second=0
  have sq := sub_eq_iff_eq_add.mp a.square
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,sq]
  ring

lemma entry61 : (b.ordinary 1 (1/2)).value 61=0 := by
  change (b.ordinary 1 (1/2)).output 3 0 .first=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,(a.pure 3).1,(a.pure 3).2,(a.pure 4).1,(a.pure 4).2,(a.pure 5).1,(a.pure 5).2]
  ring

lemma entry127 : (b.ordinary 1 (1/2)).value 127=0 := by
  change (b.ordinary 1 (1/2)).output 4 0 .second=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,(a.pure 3).1,(a.pure 3).2,(a.pure 4).1,(a.pure 4).2,(a.pure 5).1,(a.pure 5).2,(a.pure 6).1,(a.pure 6).2]
  ring

lemma entry149 : (b.ordinary 1 (1/2)).value 149=0 := by
  change (b.ordinary 1 (1/2)).output 3 1 .third=0
  norm_num [Bench.output,Bench.outer,Bench.inner,Bench.depth,Bench.change,
    Bench.axis,Bench.alpha,Bench.V,Bench.U,Bench.P,Start.ordinary,Start.bench,Start.P,
    Start.K,LineJet.triple,repeatMul,a.rate,a.zero,a.odd,(a.pure 1).1,(a.pure 1).2,(a.pure 2).1,(a.pure 2).2,(a.pure 3).1,(a.pure 3).2,(a.pure 4).1,(a.pure 4).2,(a.pure 5).1,(a.pure 5).2]
  ring

end Parity

end

end LineHinge

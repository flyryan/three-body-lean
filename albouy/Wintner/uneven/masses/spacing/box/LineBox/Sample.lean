module

public import LineBox.Transport

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

def Maps (f : Ball→Ball) (g : ℝ→ℝ) := ∀ ⦃p x⦄, Covers p x → Covers (f p) (g x)

structure LinBound (a : Lin Ball) (b : Lin ℝ) : Prop where
  c0 : Covers a.c0 b.c0
  c1 : Covers a.c1 b.c1

structure QuadBound (a : Quad Ball) (b : Quad ℝ) : Prop where
  c0 : Covers a.c0 b.c0
  c1 : Covers a.c1 b.c1
  c2 : Covers a.c2 b.c2

structure CubBound (a : Cub Ball) (b : Cub ℝ) : Prop where
  c0 : Covers a.c0 b.c0
  c1 : Covers a.c1 b.c1
  c2 : Covers a.c2 b.c2
  c3 : Covers a.c3 b.c3

lemma sampleCub {f : Ball→Ball} {g : ℝ→ℝ} (h : Maps f g) :
    CubBound (readCub count f) (readCub embed g) := by
  have u (i j : ℕ) := (Covers.nat i).mul (h (Covers.nat j))
  exact ⟨(((u 24 1).sub (u 36 2)).add (u 24 3)).sub (u 6 4),
    ((((Covers.zero).sub (u 26 1)).add (u 57 2)).sub (u 42 3)).add (u 11 4),
    (((u 9 1).sub (u 24 2)).add (u 21 3)).sub (u 6 4),
    ((((Covers.zero).sub (u 1 1)).add (u 3 2)).sub (u 3 3)).add (u 1 4)⟩

structure QuartBound (a : Quart Ball) (b : Quart ℝ) : Prop where
  c0 : Covers a.c0 b.c0
  c1 : Covers a.c1 b.c1
  c2 : Covers a.c2 b.c2
  c3 : Covers a.c3 b.c3
  c4 : Covers a.c4 b.c4

lemma sampleQuart {f : Ball→Ball} {g : ℝ→ℝ} (h : Maps f g) :
    QuartBound (readQuart count f) (readQuart embed g) := by
  have u (i j : ℕ) := (Covers.nat i).mul (h (Covers.nat j))
  exact ⟨((((u 120 1).sub (u 240 2)).add (u 240 3)).sub (u 120 4)).add (u 24 5),
    (((((Covers.zero).sub (u 154 1)).add (u 428 2)).sub (u 468 3)).add (u 244 4)).sub (u 50 5),
    ((((u 71 1).sub (u 236 2)).add (u 294 3)).sub (u 164 4)).add (u 35 5),
    (((((Covers.zero).sub (u 14 1)).add (u 52 2)).sub (u 72 3)).add (u 44 4)).sub (u 10 5),
    ((((u 1 1).sub (u 4 2)).add (u 6 3)).sub (u 4 4)).add (u 1 5)⟩

lemma endPairBounds {p : Quad Ball} {q : Lin Ball} {p' : Quad ℝ} {q' : Lin ℝ}
    (a : QuadBound p p') (b : LinBound q q') :
    Covers (endPair p q) (endPair p' q') := by
  have m:=(b.c1.mul a.c1).sub (a.c2.mul b.c0)
  exact (b.c1.mul (b.c1.mul a.c0)).sub (m.mul b.c0)

lemma trimPairBounds {p : Cub Ball} {q : Quad Ball} {p' : Cub ℝ} {q' : Quad ℝ}
    (a : CubBound p p') (b : QuadBound q q') :
    LinBound (trimPair p q) (trimPair p' q') := by
  have m:=(b.c2.mul a.c2).sub (a.c3.mul b.c1)
  exact ⟨(b.c2.mul (b.c2.mul a.c0)).sub (m.mul b.c0),
    (b.c2.mul ((b.c2.mul a.c1).sub (a.c3.mul b.c0))).sub (m.mul b.c1)⟩

lemma trimTopBounds {p : Quart Ball} {q : Cub Ball} {p' : Quart ℝ} {q' : Cub ℝ}
    (a : QuartBound p p') (b : CubBound q q') :
    QuadBound (trimTop p q) (trimTop p' q') := by
  have m:=(b.c3.mul a.c3).sub (a.c4.mul b.c2)
  exact ⟨(b.c3.mul (b.c3.mul a.c0)).sub (m.mul b.c0),
    (b.c3.mul ((b.c3.mul a.c1).sub (a.c4.mul b.c0))).sub (m.mul b.c1),
    (b.c3.mul ((b.c3.mul a.c2).sub (a.c4.mul b.c1))).sub (m.mul b.c2)⟩

lemma eliminates {f g : Ball→Ball} {F G : ℝ→ℝ} (a : Maps f F) (b : Maps g G) :
    Covers (eliminate count f g) (eliminate embed F G) :=
  let q:=sampleCub a
  let r:=trimTopBounds (sampleQuart b) q
  endPairBounds r (trimPairBounds q r)

end LineBox

module

public import LineSite.Grid

@[expose] public section
namespace LineSite
noncomputable section
open scoped Matrix Classical
open Four LineChart LineGuard


open LineArea

def first (s a : K31) (i j : ℕ) :=
  a^(j+1)*(c31 s^(i+3*j)*d31 s^j*lead (raw s i j))

def second (s a : K31) (i j : ℕ) :=
  a^(j+1)*(c31 s^(i+3*j-1)*d31 s^j*low (raw s i j))

def cross (s a : K31) (i j : ℕ) :=
  a^(j+1)*(c31 s^(i+3*j)*d31 s^j*final31 s i (j+1))

def power (s a : K31) (i : ℕ) := a^0*(c31 s^i*div31 s (i+3))

def pitch31 (s a : K31) :=
  tilt (1/120) (-(second s a 1 0)) (-(cross s a 0 0)) (power s a 0)

def square31 (s a : K31) :=
  height (1/1200) (a*l31 s) (-(second s a 1 0)) (-(cross s a 0 0))
    (power s a 0) (power s a 1) (first s a 1 0)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {G : Frame}

variable {t m : ℝ} {s a : K31}

namespace Node

variable (h : Node A G t m s a)
include h

lemma first_at (i j : ℕ) :
    Falls A (h.good.axes.sample i j .first) (first s a i j) := by
  rw [h.good.one]
  exact (h.size.pow _).mul (((h.scale.pow _).mul ((h.near.determinant h.dir).pow _)).mul
    (atLead (h.near.raw h.dir i j)))

lemma second_at (i j : ℕ) (e : 0 < i+j) :
    Falls A (h.good.axes.sample i j .second) (second s a i j) := by
  rw [h.good.two i j e]
  exact (h.size.pow _).mul (((h.scale.pow _).mul ((h.near.determinant h.dir).pow _)).mul
    (h.near.atLow (h.near.raw h.dir i j)))

lemma cross_at (i j : ℕ) :
    Falls A (h.good.axes.sample i (j+1) .third) (cross s a i j) := by
  rw [h.good.cross]
  exact (h.size.pow _).mul (((h.scale.pow _).mul ((h.near.determinant h.dir).pow _)).mul
    (h.near.atFinal h.dir i (j+1)))

lemma power_at (i : ℕ) :
    Falls A (h.good.axes.sample (i+3) 0 .third) (power s a i) := by
  rw [h.good.pure]
  exact (h.size.pow 0).mul ((h.scale.pow _).mul (h.near.quotient h.dir h.gap (i+3)))

lemma rate : Falls A h.good.axes.rate (a*l31 s) :=
  h.size.mul (h.near.first.test h.dir)

lemma pitch_at : Falls A (pitch h.good.axes) (pitch31 s a) := by
  have n:=(h.second_at 1 0 (by decide)).neg
  have k:=(h.cross_at 0 0).neg
  exact (Falls.one.div (.nat 120) (by decide)).mul
    ((((Falls.nat 48).neg.mul n).add ((Falls.nat 3).mul k)).add
      ((Falls.nat 40).mul (h.power_at 0)))

lemma square_at : Falls A (last h.good.axes) (square31 s a) := by
  have n:=(h.second_at 1 0 (by decide)).neg
  have k:=(h.cross_at 0 0).neg
  have q:=h.power_at 0
  have u:=(((Falls.nat 1860).neg.mul h.rate).mul n).add (((Falls.nat 160).mul h.rate).mul k)
  have v:=(u.add (((Falls.nat 88).mul n).mul n)).add (((Falls.nat 44).mul n).mul k)
  have w:=(v.sub (((Falls.nat 7).mul k).mul k)).sub (((Falls.nat 1600).mul h.rate).mul q)
  have b:=(w.add (((Falls.nat 1600).mul n).mul q)).add ((Falls.nat 4800).mul (h.first_at 1 0))
  exact (Falls.one.div (.nat 1200) (by decide)).mul
    ((b.add (((Falls.nat 4800).mul q).mul q)).add ((Falls.nat 7200).mul (h.power_at 1)))

end Node

end

end LineSite

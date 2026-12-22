module

public import LineHinge.Pass

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LineFold
open LineChart (Frame)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}

/-- Two nearby directions with varying mass parameters, mapped into
the dual numbers of the residue field. -/
lemma Close.difference (n : Close A G) {e t r h h' l k : ℝ} {u x y : Tangent}
    (a : Diff A e (t,r) u) (v : Diff A e (h,h') x) (w : Diff A e (l,k) y) :
    Moves (LineFold.difference A e)
      (join (draft G false t h l) (draft G false r h' k)) (chart Tangent.number u x y) := by
  unfold draft
  rw [←twin_start]
  refine Tracks.moves ?_ w
  have o:=fixed (e:=e) (firstSite (A:=A))
  let f:=LineFold.difference A e
  exact ⟨o,fixed half_reduces,fixed (four n),fixed (sixSite n),fun i j=>fixed (n.gap i j),
    fun i=>f.plus (f.times (fixed (n.B i)) v) (f.times (fixed (n.C i)) w),
    o,a,f.zero,o⟩

lemma exclude_clear (n : Close A G) {a x : F} {t h r : ℝ}
    (w : blocked a x) (p : Red A t a) (q : Red A h x) (j : Red A r a)
    (k : clear G false r) (z : FitsAll (draft G false t h 1)) : False := by
  have e : Diff A (t-r) (0,0) 0 := (difference A (t-r)).zero
  have o:=fixed (e:=t-r) (firstSite (A:=A))
  obtain ⟨s,u,v⟩:=divided (n.difference (moving p j) o e)
    (n.difference (moving p j) e o) (stable_all G false t h) k
  have vt : ∀ i,Red A (s i) (tangent a i) := v
  exact beside z (n.atPoint p q Red.one) (n.atPoint p Red.one Red.zero)
    u vt w.1 w.2.1 w.2.2.1 w.2.2.2

/-- At the fourth direction the clearing identity is the reflection
of the entire central diagram. No mass needs to vanish. -/
lemma clear_middle (d : G.v=G.u+2) : clear G false 1 := by
  intro i
  have s:=Frame.middle_symm d
  have a : G.firstTest G.middle 1=0:=Frame.rev_out d s 1
  have b:=Frame.rev_out d s i
  unfold Frame.middle at a
  rw [Frame.first_linear] at a
  unfold Frame.firstTest at a
  unfold Frame.middle Strait.moment at b
  rw [Frame.mean_linear,Frame.out_linear] at b
  simp only [polar,Start.P,raw_linear,third,Bool.false_eq_true,↓reduceIte,one_mul,
    zero_mul,zero_add,add_zero]
  have eqo (x : Four.Label → ℝ) : G.high x-G.low x=G.out 1 x := by rw [Frame.out,one_mul]
  simp only [eqo]
  change G.out 1 (Strait.moment G.B G.X (LineChart.Y 1) 1) *
    G.out 1 (Strait.moment G.C G.X (LineChart.Y 1) i) -
    G.out 1 (Strait.moment G.C G.X (LineChart.Y 1) 1) *
    G.out 1 (Strait.moment G.B G.X (LineChart.Y 1) i) = 0
  unfold Strait.moment
  unfold Strait.moment at a
  linear_combination G.out 1 (Strait.mean G.B G.X (fun j k=>
      Beam.rel G.X (LineChart.Y 1) j k ^ 1))*b -
    G.out 1 (Strait.mean G.B G.X (fun j k=>
      Beam.rel G.X (LineChart.Y 1) j k ^ i))*a

lemma finite_case (n : Close A G) (d : G.v=G.u+2) {a x : FieldAt A} {t h : ℝ}
    (p : Over A t a) (q : Over A h x) (z : FitsAll (draft G false t h 1)) : False := by
  have k:=pass z (n.over p q Over.one)
  rcases finite k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact exclude_clear n jam₀ (by simpa only [Red,map_ofNat,map_zero] using p)
      (by simpa only [Red,map_ofNat,map_neg] using q) Red.zero (clear_at G G.omit2) z
  · exact exclude_clear n jam₁ (by simpa only [Red,map_one] using p)
      (by simpa only [Red,map_ofNat] using q) Red.one (clear_middle d) z
  · exact exclude_clear n jam₂ (by simpa only [Red,map_ofNat] using p)
      (by simpa only [Red,map_ofNat] using q) n.tip (clear_at G G.omit0) z
  exact exclude_clear n jam₃ (by simpa only [Red,map_ofNat] using p)
    (by simpa only [Red,map_ofNat] using q) n.bit (clear_at G G.omit1) z

end

end LineHinge

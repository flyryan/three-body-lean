module

public import LineHinge.Place

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open Four (Label)
open LineChart (Frame)
open LineFold (firstSite half_reduces draft blend scale reduce red_iff FitsAll)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67] {G : Frame}

lemma Close.gap (h : Close A G) (i j : Label) :
    Red A (G.X j-G.X i)⁻¹ (Int.cast (gaps i j)) := by
  rw [show (Int.cast (gaps i j):F)=(nodes j-nodes i)⁻¹ from
    (show ∀ i j,(Int.cast (gaps i j):F)=(nodes j-nodes i)⁻¹ by decide +kernel) i j]
  by_cases k:i=j
  · subst j
    rw [sub_self,sub_self,inv_zero,inv_zero]
    exact Red.zero
  rw [←one_div,←one_div]
  exact Red.one.div ((h.base j).sub (h.base i)) (apart i j k)

lemma Close.B (h : Close A G) (i : Label) : Red A (G.B i) (Int.cast (leftMass i)) := by
  rw [show (Int.cast (leftMass i):F)=bRow i from
    (show ∀ i,(Int.cast (leftMass i):F)=bRow i by decide +kernel) i]
  exact h.atB i

lemma Close.C (h : Close A G) (i : Label) : Red A (G.C i) (Int.cast (rightMass i)) := by
  rw [show (Int.cast (rightMass i):F)=cRow i from
    (show ∀ i,(Int.cast (rightMass i):F)=cRow i by decide +kernel) i]
  exact h.atC i


lemma four (h : Close A G) : Red A G.u (Int.cast 4) := by rw [Int.cast_ofNat];exact h.x
lemma sixSite (h : Close A G) : Red A G.v (Int.cast 6) := by rw [Int.cast_ofNat];exact h.y

lemma Close.over (n : Close A G) {t h l : ℝ} {a x y : FieldAt A}
    (u : Over A t a) (v : Over A h x) (w : Over A l y) :
    Moves (scale A) (draft G false t h l) (chart Int.cast a x y) := by
  refine Tracks.moves ?_ w
  have e:=red_iff.mp (firstSite (A:=A))
  exact ⟨e,red_iff.mp half_reduces,red_iff.mp (four n),red_iff.mp (sixSite n),
    fun i j=>red_iff.mp (n.gap i j),fun i=>Over.add ((red_iff.mp (n.B i)).mul v)
      ((red_iff.mp (n.C i)).mul w),e,u,Over.zero,e⟩

lemma Close.atPoint (n : Close A G) {t h l : ℝ} {a x y : F}
    (u : Red A t a) (v : Red A h x) (w : Red A l y) :
    Moves (reduce A) (draft G false t h l) (chart Int.cast a x y) := by
  refine Tracks.moves ?_ w
  exact ⟨firstSite,half_reduces,four n,sixSite n,n.gap,
    fun i=>Red.add ((n.B i).mul v) ((n.C i).mul w),firstSite,u,Red.zero,firstSite⟩

lemma pass
    {a x l : FieldAt A} {s : Start ℝ} (h : FitsAll s)
    (w : Moves (scale A) s (chart Int.cast a x l)) :
    Satisfies a x l := by
  have c (z : ℤ) : (scale A).ok (Int.cast z) (Int.cast z) := Over.int z
  have h₂ : Over A (1/2) 34 := by
    have y : Over A 2 2 := by simpa using (Over.nat (A:=A) 2)
    have m : (67:FieldAt A)=0:=by simpa using CharP.cast_eq_zero (FieldAt A) 67
    have k : (1:FieldAt A)=34*2 := by linear_combination -m
    have z : (2:FieldAt A)≠0 := by intro hz;rw [hz,mul_zero] at k;exact one_ne_zero k
    have:=Over.one.div y z
    rwa [show (1:FieldAt A)/2=34 from (div_eq_iff z).2 k] at this
  have r:=w.ordinary c (s:=Int.cast 34) (r:=1/2) (by
    change Over A (1/2) (Int.cast 34)
    simpa using h₂)
  obtain ⟨a₀,a₁,a₂⟩:=h.ordinary
  exact ⟨Over.eq (w.sixth c) Over.zero a₀,Over.eq (r.check1 c false) Over.zero a₁,
    Over.eq (r.check2 c) Over.zero a₂⟩

end

end LineHinge

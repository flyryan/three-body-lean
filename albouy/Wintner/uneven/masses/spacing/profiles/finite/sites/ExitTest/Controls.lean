module

public import ExitTest.Result

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Beam Set Filter Topology Compass LineCensus
open scoped Matrix Classical
variable {G : ℝ} {m : Four.Label→ℝ} {u b : Row Four.Label ℝ}

namespace Controls

/-- If the normal test is omitted, even identically zero offsets pass all
the polynomial equations on a collinear velocity diagram. -/
theorem no_rank {c : Certificate (Name Four.Label)} (h : Verified c) (p : ∀ i,0<m i)
    (d : Four.Apart u) (a : Straight u) :
    zeros (equations c) (data m u 0) ∧
    MvPolynomial.aeval (data m u 0) (rankTest Four.Label)=0 ∧
    ¬ Realized m u 0 := by
  obtain ⟨n,h₀,h₁⟩:=of_straight a
  have y : Common u 0 := ⟨n,h₀,h₁,by simp⟩
  obtain ⟨T,q,v,s,d'⟩:=Outbound.prescribe p d (0 : Row Four.Label ℝ)
  obtain ⟨w,z,b⟩:=(fixed_iff 0 s d').mpr y
  refine ⟨(h.flat s d').mp (s.late.mono fun t g => ⟨w,z,b t g⟩),
    (rank_iff m u 0).mpr y,?_⟩
  rintro ⟨T',q',v',s',e,_,f⟩
  exact f ((fixed_iff 0 s' e).mpr y)

def transverse : Row Four.Label ℝ :=
  ![![0,0,0],![1,0,0],![0,1,0],![0,0,0]]

theorem rank {a : ℝ} :
    ¬ Common (Chords.speed (LineCensus.row 1 1 a)) transverse := by
  rintro ⟨n,h,x,y⟩
  have e:=x 1 0
  have f:=y 1 0
  have g:=y 2 0
  norm_num [Chords.speed,LineCensus.row,transverse,dotProduct,Fin.sum_univ_three] at e f g
  apply h
  funext i
  fin_cases i
  · exact f
  · exact g
  · exact e

lemma positive {a : ℝ} (w : 0<a) :
    Four.Apart (Chords.speed (LineCensus.row 1 1 a)) := by
  have e:= (increasing (a:=1) (b:=1) (by norm_num) (by norm_num) w).injective
  exact fun i j h v => h (e (congrFun v 2))

lemma accept {a : ℝ} (w : 0<a) (f : Realized m (Chords.speed (LineCensus.row 1 1 a)) transverse) :
    OptionAt m 1 1 a := by
  obtain ⟨T,q,v,s,_,b,n⟩:=f
  have r : Separate (fun i => 1*m i) (Ioi T) q v (Chords.speed (LineCensus.row 1 1 a)) := by
    simpa using s
  refine ⟨1,zero_lt_one,_,q,v,_,_,r,s.late.mono b,n,vertical_line _,unitZ,?_,?_,?_,?_⟩
  · rw [vertical]
    exact increasing zero_lt_one zero_lt_one w
  all_goals norm_num [vertical,LineCensus.row]

/-- For every mass list the rank test accepts both of these inputs, but
at least one fails the equations. Both have collinear limiting velocities. -/
theorem no_equations {c : Certificate (Name Four.Label)} (h : Verified c)
    (p : ∀ i,0<m i) :
    ∃ a : ℝ, (a=1 ∨ a=2) ∧
      let u:=Chords.speed (LineCensus.row 1 1 a)
      Input m u transverse (data m u transverse) ∧
      MvPolynomial.aeval (data m u transverse) (rankTest Four.Label) ≠ 0 ∧
      ¬zeros (equations c) (data m u transverse) := by
  have k (a : ℝ) (w : 0<a)
      (e : zeros (equations c) (data m (Chords.speed (LineCensus.row 1 1 a)) transverse)) :
      OptionAt m 1 1 a := by
    refine accept w ((h.exact 0 m _ _ p).mpr ⟨_,?_,e,mt (rank_iff _ _ _).mp rank⟩)
    exact (input_iff _).mpr ⟨positive w,rfl⟩
  have y : ∃ a : ℝ, (a=1 ∨ a=2) ∧
      ¬ zeros (equations c) (data m (Chords.speed (LineCensus.row 1 1 a)) transverse) := by
    by_contra! z
    have e:=last_gap p (k 1 zero_lt_one (z _ (.inl rfl))) (k 2 (by norm_num) (z _ (.inr rfl)))
    norm_num at e
  obtain ⟨a,w,x⟩:=y
  have g : 0<a := by rcases w with rfl|rfl <;> norm_num
  exact ⟨a,w,(input_iff _).mpr ⟨positive g,rfl⟩,mt (rank_iff _ _ _).mp rank,x⟩

/-- A false reciprocal sign violates the positive branch, even when its
square is correct. -/
theorem wrong_sign {z : Name Four.Label → ℝ} {i j : Four.Label} (a : i≠j)
    (e : z (Name.R i j)<0) : ¬ Input m u b z :=
  fun h => not_lt_of_ge (h.gap i j a).1.le e

end Controls

end ExitTest

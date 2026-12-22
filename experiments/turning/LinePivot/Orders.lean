module

public import LinePivot.Grades

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

namespace Frame.Paired

variable {F : Frame} {ι : Type} {a : Axis ι} {t m : ι→ℝ}
variable (z : Track a t m) (h : ∀ i,F.Good (t i) (m i))
variable (p : F.Paired)
include z p

lemma bounds : MomentBound a (fun i=>(h i).pivot) := by
  refine ⟨pivot_rate z h,?_⟩
  intro r n k
  by_cases l : 0<n+k
  · cases r with
    | first => exact pivot_first z h l
    | second => exact pivot_second z h l
    | third =>
      cases k with
      | succ k => exact pivot_cross z h n k
      | zero =>
        match n with
        | 0 => omega
        | 1 => exact (Grade.zero _ _ _).congr fun i=>(h i).pivot_fit.mass1.symm
        | 2 => exact (Grade.const _ (-1) (by decide)).congr fun i=>(h i).pivot_fit.mass2.symm
        | n+3 => exact pivot_pure z h p n
  have t₀ : n=0:=by omega
  have u₀ : k=0:=by omega
  subst n k
  cases r
  · refine (pivot_rate z h).neg.congr ?_
    intro i
    rw [(h i).pivot_fit.mass0]
    rfl
  · exact (Grade.zero _ _ _).congr fun i=>by rw [(h i).pivot_fit.mass0];rfl
  · exact (Grade.zero _ _ _).congr fun i=>by rw [(h i).pivot_fit.mass0];rfl

omit z in
theorem horizontal {s : ℝ} (t : ι→ℝ) (h : ∀ i,F.Good (t i) s) (n : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree≤2*(n-5) ∧ ∀ i,p.eval (t i)=test (h i).pivot n :=
  ((bounds (Track.direction t s) h p).result n).bound

omit z in
theorem vertical {s : ℝ} (m : ι→ℝ) (h : ∀ i,F.Good s (m i)) (n : ℕ) :
    ∃ p : Polynomial ℝ, p.natDegree≤n-5 ∧ ∀ i,p.eval (m i)=test (h i).pivot n := by
  obtain ⟨p,d,r⟩:=((bounds (Track.scalar m s) h p).result n).bound
  exact ⟨p,by simpa using d,r⟩

end Frame.Paired

end

end LineChart

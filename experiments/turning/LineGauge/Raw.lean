module

public import LineGauge.Transform

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

lemma readings (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s)
    (f : d=moment m r b e 1 0 .third) :
    direct s = Model.form (moment m r b e) p d
      (d*moment m r b e 1 0 .first-p) (moment m r b e 1 0 .second) := by
  funext i j
  have nd : d≠0:=f.symm ▸ nonzero hr t
  have z:=position hr t f
  have c:=compare t i j
  rw [transform hr _ z,z] at c
  unfold Model.form
  refine solve nd ?_
  rw [←eval_term f (center t)]
  exact c

end Rows

namespace Model

def table (M : Table ℝ) :=
  let p:= -(M 2 0 .third)/2
  let d:=M 1 0 .third
  form M p d (d*M 1 0 .first-p) (M 1 0 .second)

def values (M : Table ℝ) := fetch 1 (table M)
def last (M : Table ℝ) := LineApex.fetch 1 (table M)

def before (s : Data) := fetch s.rate (direct s)

open LineApex (readings Tests)

lemma convert (s : Data) (k : ℕ) {n : ℕ} {u : Form} (h : fits n u=true) :
    weigh 1 (lift s 1) k u=weigh 1 (before s) k u := by
  induction u with
  | nil => rfl
  | cons q t ih =>
    obtain ⟨m,l⟩:=q
    rw [fits,List.all_cons,Bool.and_eq_true,Bool.and_eq_true] at h
    have e : ∀ i∈l,i∈smallKeys ∧ 13 ≤ i := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using h.1.2
    have w : l.map (lift s 1)=l.map (before s) := by
      apply List.map_congr_left
      intro i j
      simp only [lift,wrap,one_mul,ite_self]
      have g:=(e i j).2
      unfold assign
      split <;> first | rfl | omega
    rw [weigh,weigh,w,ih h.2]

lemma same_tests {m X Y Z : List4} {s : Data} (t : Trace m X Y Z s) :
    Tests (before s) (readings s) := by
  have h:=t.tests
  simp only [Tests,LineApex.setup,LineApex.early,LineApex.corrected,
    convert s _ h6_ok,convert s _ s7_ok,convert s _ b7_ok,convert s _ v8_ok,
    convert s _ f8_ok,convert s _ u8_ok,convert s _ a9_ok,convert s _ b9_ok,
    convert s _ c9_ok,convert s _ d9_ok,convert s _ e9_ok,convert s _ a10_ok,
    convert s _ b10_ok,convert s _ c10_ok,convert s _ d10_ok,convert s _ e10_ok] at h
  exact h

end Model

end
end LineGauge

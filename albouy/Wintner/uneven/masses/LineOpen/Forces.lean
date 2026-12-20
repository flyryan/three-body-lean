module

public import LineOpen.Graph

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}
variable {X T Y : α→Vec ℝ} {x t y : Vec ℝ} {m : α→Vec ℝ} {μ : Vec ℝ}
  {l : α→ℝ} {b : ℝ}

lemma increasing {a b : ℝ} (ha : 2<a) (hb : a<b) :
    StrictMono (sites a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (absurd h (by decide)) | simp [sites]
  all_goals linarith

def Edges (W : Window α) (X : α→Vec ℝ) (x : Vec ℝ) :=
  ∀ i j, W.sends (fun a=>baseEdges (X a) i j) (baseEdges x i j)

lemma Vals.edges (r : Vals W X x) (h : ∀ i,StrictMono (X i)) (k : StrictMono x) :
    Edges W X x := by
  intro i j
  have e : W.sends (fun a=>|X a j-X a i|) |x j-x i| := by
    rcases le_total i j with d|d
    · have g (a : α) := abs_of_nonneg (sub_nonneg.mpr ((h a).monotone d))
      simp only [g,abs_of_nonneg (sub_nonneg.mpr (k.monotone d))]
      exact (r j).sub (r i)
    · have g (a : α) := abs_of_nonpos (sub_nonpos.mpr ((h a).monotone d))
      simp only [g,abs_of_nonpos (sub_nonpos.mpr (k.monotone d))]
      exact ((r j).sub (r i)).neg
  exact e.inv.pow 3

theorem acceleration {U : α→Pairs ℝ} {u : Pairs ℝ}
    (r : Vals W m μ) (s : ∀ i j,W.sends (fun a=>U a i j) (u i j))
    (t : Vals W Y y) (i : Label) :
    W.sends (fun a=>accel (m a) (U a) (Y a) i) (accel μ u y i) :=
  Window.sends.sum (f:=fun a j=>m a j*U a i j*(Y a j-Y a i))
    (g:=fun j=>μ j*u i j*(y j-y i)) Finset.univ fun j=>
      ((r j).mul (s i j)).mul ((t j).sub (t i))

namespace Edges
theorem grav (e : Edges W X x) (r : Vals W m μ) (s : Vals W Y y) :
    Vals W (fun a=>gravity (m a) (X a) (Y a)) (gravity μ x y) := by
  have v := acceleration (U:=fun a=>baseEdges (X a)) r e s
  exact fun i=>(v i).sub (v 0)

theorem coupled (e : Edges W X x) (z : Vals W X x) (r : Vals W m μ) (s : Vals W T t) (q : Vals W Y y) :
    Vals W (fun a=>pair (m a) (X a) (T a) (Y a)) (pair μ x t y) := by
  have h (i j) : W.sends (fun a=>tilt (X a) (T a) i j) (tilt x t i j) :=
    (e i j).mul (((s j).sub (s i)).div ((z j).sub (z i)))
  have v := acceleration (U:=fun a=>tilt (X a) (T a)) r h q
  exact fun i=>(v i).sub (v 0)
end Edges

theorem balance {f g : α→ℝ} {v w : ℝ}
    (r : Vals W m μ) (s : Vals W (fun i=>sites (f i) (g i)) (sites v w))
    (e : Edges W (fun i=>sites (f i) (g i)) (sites v w))
    (c : W.sends l b) (h : ∀ i,Balanced (m i) (f i) (g i) (l i)) :
    Balanced μ v w b := by
  intro i
  exact (e.grav r s i).matches (c.neg.mul (s i)) (fun a=>h a i)

end LineOpen

import StretchContact

/-! On a fixed line every split of the two directed gaps satisfies all position equations. At a midpoint choose a different base for this argument only. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge} {j : Bool}


open MvPolynomial
def OnLine (r : Snapshot) (q : Point) :=
  Ruler.x r.1.pair ×₃ Ruler.x q=0 ∧ Ruler.x r.1.pair ×₃ Ruler.y q=0

def Linear (S : Set Snapshot) :=
  Ruler.Fixed S ∧ ∀ f∈positionEquations S, ∀ r∈S, ∀ q, OnLine r q → eval q f=0

lemma Linear.tangent (w : Linear S) : tangent S := by
  intro f k r i
  apply contact
  intro a
  obtain ⟨h,b,d⟩ := w.1 _ i
  apply w.2 f k r i
  change Ruler.x r.1.pair ×₃ (Ruler.x r.1.pair+a • Ruler.x r.2.pair)=0 ∧
    Ruler.x r.1.pair ×₃ (Ruler.y r.1.pair+a • Ruler.y r.2.pair)=0
  have u : Ruler.x r.1.pair ×₃ Ruler.y r.1.pair=0 := h
  rw [cross_sum,cross_sum,cross_scaled,cross_scaled,cross_self,b,d,u,smul_zero,add_zero]
  exact ⟨rfl,rfl⟩

lemma same_line {q : Point} (v : m.Valid r) (i : area r=0) (a : OnLine r q)
    (n : ∀ j, Axial.axis t j r.1.pair≠0) :
    ∃ b c : ℝ, q=resize t r.1.pair b c := by
  have g (j) := Symmetry.Gram.Coordinates.proportional
    (Ruler.axes (Ruler.x_ne v) i a.1 a.2 t j) (norm_positive (n j)).ne'
  obtain ⟨b,l⟩ := g false
  obtain ⟨c,h⟩ := g true
  have u := base_alt t (b • B t r.1.pair) (c • Axial.H t r.1.pair)
  exact ⟨b,c,unique (t:=t) (l.trans u.1.symm) (h.trans u.2.symm)⟩

theorem linear (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (z : Ruler.Straight S) (n : ¬algebraicRates S) :
    Linear S := by
  have f := z.fixed s (first_order (fun _ i => (s i).1) u)
  refine ⟨f,?_⟩
  intro g k r i q l
  obtain ⟨t,b⟩ := Ruler.selected (s i).1
  obtain ⟨a,c,rfl⟩ := same_line (s i).1 (z _ i) l b
  have w : Axes t S := ⟨⟨r,i,b⟩,fun _ j =>
    Ruler.axes (Ruler.x_ne (s j).1) (z _ j) (f _ j).2.1 (f _ j).2.2 t⟩
  exact w.scales s p u n g k r i a c

end
end Three.Stretch

import MarkedPoint

/-! At a pole of the free parameter the six factors are evaluated
in the residue field. Only each plus root has to be separated. -/
namespace Three.ZPlane
noncomputable section
open SquareClasses
variable {E : Type*} [Field E] {D : E → E} {d : Law D}
  {q x y u v ρ : Fin 3 → E}

def Cuts {D : E → E} (d : Law D) (q : Fin 3 → E) :=
  ∀ i, ∃ t, Simple d t (q i) ∧ ∀ j, i≠j → Away d t (q j)

lemma affine_cuts (d : Law D) (dx : ∀ i, D (x i)=u i) (dy : ∀ i, D (y i)=v i)
    (du : ∀ i, D (u i)=0) (dv : ∀ i, D (v i)=0) (nu : ∀ i, u i≠0)
    (pp : ∀ i j, i≠j → u i*x j-u j*x i≠0)
    (pm : ∀ i j, u i*y j-v j*x i≠0) (sq : ∀ i, q i=x i*y i) :
    Cuts d q := by
  intro i
  let t := -x i/u i
  have e : x i+u i*t=0 := by unfold t;field_simp [nu i];ring
  have escape (a b : E) (w : u i*a-b*x i≠0) : a+b*t≠0 := by
    intro z
    exact w (by linear_combination (u i)*z-b*e)
  have m (j) := Away.shift d (dy j) (dv j) (escape _ _ (pm i j))
  refine ⟨t,?_,?_⟩
  · rw [sq]
    exact (Simple.shift d (dx i) (du i) e (nu i)).mul (m i)
  intro j h
  rw [sq j]
  exact (Away.shift d (dx j) (du j) (escape _ _ (pp i j h))).mul (m j)

lemma Cuts.seven [CharZero E] (k : Cuts d q) : Seven (track d).ratios (q 0) (q 1) (q 2) := by
  obtain ⟨a,p,g⟩ := k 0
  obtain ⟨b,r,h⟩ := k 1
  obtain ⟨c,s,-⟩ := k 2
  refine ⟨p.ratio,r.ratio,s.ratio,p.odd,r.odd,s.odd,?_,?_,?_,?_⟩
  · rw [mul_comm];exact (p.mul (g 1 (by decide))).odd
  · rw [mul_comm];exact (p.mul (g 2 (by decide))).odd
  · rw [mul_comm];exact (r.mul (h 2 (by decide))).odd
  · rw [mul_comm _ (q 0)]
    exact (p.mul ((g 2 (by decide)).mul (g 1 (by decide)))).odd

def generated (B : Subring E) (ρ : Fin 3 → E) :=
  ∀ S : Subring E, B ≤ S → (∀ i, ρ i∈S) → FieldInside S → ∀ x, x∈S

lemma generated.mono {B S : Subring E} (h : generated B ρ) (e : B ≤ S) :
    generated S ρ := fun T k => h T (e.trans k)

abbrev Indep (B : Subring E) (ρ : Fin 3 → E) :=
  Seven B (ρ 0*ρ 0) (ρ 1*ρ 1) (ρ 2*ρ 2)

lemma generated.span [CharZero E] {B : Subring E} (h : generated B ρ)
    (f : FieldInside B) (s : Indep B ρ) : ∀ x, x∈tower s := by
  apply h (tower s) (tower_in s) _ (tower_field s f)
  intro i
  fin_cases i
  · exact tower_x s
  · exact tower_y s
  · exact tower_z s

lemma generated.sign [CharZero E] {B : Subring E} (h : generated B ρ)
    (f : FieldInside B) (s : Indep B ρ) (i : Fin 3) :
    ∃ σ : E →+* E, (∀ x∈B, σ x=x) ∧ ∀ j, σ (ρ j)=if i=j then -ρ j else ρ j := by
  let r := fun j => if i=j then -ρ j else ρ j
  have sq (j) : r j*r j=ρ j*ρ j := by unfold r;split <;> ring
  obtain ⟨T,t,b,u,v,w⟩ := sign_pairs f s
    (x:=ρ 0) (y:=ρ 1) (z:=ρ 2) rfl rfl rfl (sq 0) (sq 1) (sq 2)
  have incl : B ≤ fstSet T := fun y hy => ⟨y,b ⟨hy,rfl⟩⟩
  have inc (j : Fin 3) : ρ j∈fstSet T := by
    fin_cases j
    · exact ⟨_,u⟩
    · exact ⟨_,v⟩
    · exact ⟨_,w⟩
  obtain ⟨σ,e⟩ := sign_lift t (h (fstSet T) incl inc (field_fstSet t))
  refine ⟨σ,fun x m => e x x (b ⟨m,rfl⟩),?_⟩
  intro j
  fin_cases j
  · exact e _ _ u
  · exact e _ _ v
  · exact e _ _ w

end
end Three.ZPlane

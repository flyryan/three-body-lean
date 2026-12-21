module

public import LineArea.Degree

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


def cost : Slot → ℕ
  | .first => 0
  | .second => 1
  | .third => 3

def shiftCost : Slot → ℕ
  | .third => 1
  | _ => 0

/-- Polynomials in two edge slopes. The coefficient of r^i d^j
spends i+3j before counting the degree in the varying parameter. -/
inductive Edge {ι : Type} (a : Axis ι) (n k : ℕ) : (ι → ℝ → ℝ → ℝ) → Prop
  | term (i j : ℕ) {f : ι → ℝ} (h : Grade a n (k+i+3*j) f) :
      Edge a n k (fun x r d=>f x*(r^i*d^j))
  | add {f g} (p : Edge a n k f) (q : Edge a n k g) :
      Edge a n k (fun x r d=>f x r d+g x r d)

variable {ι : Type} {a : Axis ι} {n k m l : ℕ}
  {f g : ι → ℝ → ℝ → ℝ} {b : ι → ℝ}

lemma Edge.congr (p : Edge a n k f) (e : ∀ i r d, f i r d=g i r d) : Edge a n k g :=
  (funext fun i => funext fun r => funext (e i r)) ▸ p

lemma Grade.flat (p : Grade a n k b) : Edge a n k (fun x _ _=>b x) := by
  simpa using Edge.term 0 0 (a:=a) (n:=n) (k:=k) (f:=b) (by simpa using p)

lemma Edge.move (p : Edge a n k f) (e : n+l ≤ m+k) : Edge a m l f := by
  induction p with
  | term i j h => exact Edge.term i j (h.move (by omega))
  | add _ _ u v => exact u.add v

lemma Edge.left (u v : ℕ) (q : Edge a m l g) (h : Grade a n (k+u+3*v) b) :
    Edge a (n+m) (k+l) (fun x r d=>(b x*(r^u*d^v))*g x r d) := by
  induction q with
  | @term i j f p =>
    apply (Edge.term (u+i) (v+j) (a:=a) (k:=k+l) ((h.mul p).move (m:=n+m) (by omega))).congr
    intro x r d
    rw [pow_add,pow_add]
    ring
  | add _ _ p q =>
    exact (p.add q).congr fun _ _ _=>by rw [mul_add]

lemma Edge.mul (p : Edge a n k f) (q : Edge a m l g) :
    Edge a (n+m) (k+l) (fun x r d=>f x r d*g x r d) := by
  induction p with
  | term i j h => exact Edge.left i j q h
  | add _ _ u v => exact (u.add v).congr fun _ _ _=>by rw [add_mul]

lemma Edge.scale (p : Edge a n k f) (b : ℝ) :
    Edge a n k (fun x r d=>b*f x r d) := by
  simpa only [zero_add] using (Grade.const a b (le_refl 0)).flat.mul p

lemma Edge.sum {τ : Type} (s : Finset τ) (r : ι → ℝ → ℝ → τ → ℝ)
    (h : ∀ j∈s, Edge a n k (fun i u v=>r i u v j)) :
    Edge a n k (fun i u v=>∑ j∈s,r i u v j) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Grade.zero a n k).flat
  | @insert x s t ih =>
    simp only [sum_insert t]
    exact (h x (mem_insert_self _ _)).add (ih fun j z=>h j (mem_insert_of_mem z))

lemma Edge.line {v : ι → LineJet.Row ℝ}
    (h : ∀ i, Grade a n (k+cost i) (fun x=>v x i)) :
    Edge a n k (fun x=>lin (v x)) := by
  have e₁ := (h .first).flat
  have e₂ := Edge.term 1 0 (a:=a) (n:=n) (k:=k) ((h .second).move (by simp [cost]))
  have e₃ := Edge.term 0 1 (a:=a) (n:=n) (k:=k) ((h .third).move (by simp [cost]))
  refine ((e₁.add e₂).add e₃).congr ?_
  intro i r d
  simp [lin,mul_comm]

lemma Edge.apply {obs : ι→Observe} (p : Edge a n k f)
    (h : ∀ i j, Grade a (1+i+3*j) l (fun x => obs x (fun r d=>r^i*d^j))) :
    Grade a (n+1) (k+l) (fun x=>obs x (f x)) := by
  induction p with
  | @term i j y r =>
    refine ((r.mul (h i j)).move (by omega)).congr ?_
    intro x
    exact (map_smul (obs x) (y x) (fun r d=>r^i*d^j)).symm
  | @add f g _ _ u v =>
    refine (u.add v).congr ?_
    intro x
    exact (map_add (obs x) (f x) (g x)).symm

end

end LineArea

module

public import LineChart.Quadratic

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! Polynomial dependence of the unscaled edge moments on the
direction. An edge in the first three sites is independent of t.
The remaining incident mass has degree at most one. -/

lemma sum_small {ι τ : Type} {a : Axis ι} {n : ℕ}
    (s : Finset τ) (r : ι → τ → ℝ)
    (h : ∀ j∈s, Small a n (fun i=>r i j)) :
    Small a n (fun i=>∑ j∈s,r i j) := by
  induction s using Finset.induction_on with
  | empty => simpa using Small.const a 0 n
  | @insert x s t ih =>
    simp only [sum_insert t]
    exact (h x (mem_insert_self _ _)).add (ih fun j z=>h j (mem_insert_of_mem z))

namespace Frame

variable (F : Frame)
variable {ι : Type} {a : Axis ι} {t : ι→ℝ}

def raw (s : ℝ) (n k : ℕ) :=
  Strait.mean (F.N s) F.X fun i j => (Beam.rel F.X (Y s) i j)^n*(Beam.rel F.X W i j)^k

lemma raw_zero (s : ℝ) (n : ℕ) :
    F.raw s n 0=Strait.moment (F.N s) F.X (Y s) n := by
  simp [raw,Strait.moment]

lemma small_r (h : Small a 1 t) (i j : Label) :
    Small a 1 (fun s=>Beam.rel F.X (Y (t s)) i j) := by
  refine ((Small.const a (Beam.rel F.X (Y 0) i j) 1).add
    (h.scale (Beam.rel F.X W i j))).congr ?_
  intro s
  simp only [Beam.rel,y_split (t s)]
  ring

def piece (s : ℝ) (n k : ℕ) (i j : Label) :=
  Strait.pull (F.N s) F.X i j * ((Beam.rel F.X (Y s) i j)^n*(Beam.rel F.X W i j)^k)

lemma edge_small {p : ℕ} {j : Label} (h : Small a 1 t) (n k : ℕ) (i : Label)
    (w : Small a p (fun z=>F.N (t z) j)) :
    Small a (p+n) (fun z=>F.piece (t z) n k i j) := by
  have g:=w.mul ((F.small_r h i j).pow n)
  rw [one_mul] at g
  refine (g.scale ((|F.X j-F.X i|⁻¹)^3*(F.X j-F.X i)*(Beam.rel F.X W i j)^k)).congr ?_
  intro z
  unfold piece Strait.pull
  ring

lemma small_raw (h : Small a 1 t) (n k : ℕ) (i : Label) :
    Small a (n+2) (fun z=>F.raw (t z) n k i) := by
  refine sum_small univ (fun z=>F.piece (t z) n k i) ?_
  intro j _
  exact (F.edge_small h n k i (F.small_N h j)).up (by omega)

lemma small_front (h : Small a 1 t) {n k : ℕ} (l : 0<n+k) (i : Label) (e : i≠3) :
    Small a (n+1) (fun z=>F.raw (t z) n k i) := by
  refine sum_small univ (fun z=>F.piece (t z) n k i) ?_
  intro j _
  by_cases b : j=3
  · subst j
    exact (F.edge_small h n k i (F.small_last h)).up (by omega)
  have v : Beam.rel F.X W i j=0 := by simp [Beam.rel,w_vanish i e,w_vanish j b]
  by_cases y : k=0
  · have h0 (s : ℝ) : Beam.rel F.X (Y s) i j=Beam.rel F.X (Y 0) i j := by
      simp only [Beam.rel,y_split s,w_vanish i e,w_vanish j b,mul_zero,add_zero]
    refine (((F.small_N h j).up (m:=n+1) (by omega)).scale
      ((|F.X j-F.X i|⁻¹)^3*(F.X j-F.X i)*(Beam.rel F.X (Y 0) i j)^n)).congr ?_
    intro z
    rw [piece,h0 (t z),y,pow_zero]
    unfold Strait.pull
    ring
  refine (Small.const a 0 _).congr ?_
  intro z
  rw [piece,v,zero_pow y,mul_zero,mul_zero]

end Frame

end

end LineChart

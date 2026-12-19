module

public import Four.Opposites

/-! Physical four-body case of the moving-plane question with constant
affine relations. It suffices that a fixed dependence hold near a
single noncollinear instant. No spin or energy assumption is used. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt Set Filter Topology
open scoped Matrix
variable {m c : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
    {u : ℝ}

def Affine (I : Set ℝ) (q : ℝ → Row Label ℝ) : Prop :=
  ∃ c : Label → ℝ, (∃ i, c i ≠ 0) ∧ ∑ i, c i = 0 ∧ ∀ t∈I, ∑ i, c i • q t i = 0

theorem Parallelogram.affine (h : Parallelogram m I q v) : Affine I q := by
  obtain ⟨i,j,k,l,r,_,_,a⟩ := h
  let c (t) : ℝ := if t=i ∨ t=k then 1 else -1
  have x : c i = 1 := by simp [c]
  have y : c j = -1 := by simp [c,r.ij.symm,r.jk]
  have z : c k = 1 := by simp [c]
  have f : c l = -1 := by simp [c,r.il.symm,r.kl.symm]
  refine ⟨c,⟨i,by rw [x];norm_num⟩,?_,?_⟩
  · rw [r.sum,x,y,z,f];norm_num
  intro t ht
  rw [r.sum,x,y,z,f,one_smul,neg_smul,one_smul,one_smul,neg_smul,one_smul]
  calc
    _ = (q t i+q t k)-(q t j+q t l) := by abel
    _ = 0 := sub_eq_zero.mpr (a t ht).1

theorem Physical.local_affine (s : Physical m I q v)
    (hu : u ∈ I) (w : Wide (q u)) (np : ¬Plane I q)
    (nz : ∃ i, c i ≠ 0) (bal : ∑ i, c i = 0)
    (zero : ∀ᶠ t in 𝓝 u, ∑ i, c i • q t i = 0) : Parallelogram m I q v := by
  have g : Depend (0 : Derivation ℤ ℝ ℝ) (q u) c := ⟨fun _ => rfl,bal,zero.self_of_nhds⟩
  obtain ⟨x,y,a,b,t⟩ := g.chart nz w
  have h := s.tipped hu w t.flat np
  obtain ⟨i,j,k,l,e,f,r,s₁,s₂⟩ := s.witness hu h nz bal zero
  exact s.opposites hu e f r s₁ s₂

theorem Physical.affine_iff (s : Physical m I q v) (hu : u ∈ I) (w : Wide (q u))
    (np : ¬Plane I q) : Affine I q ↔ Parallelogram m I q v := by
  constructor
  · rintro ⟨c,n,b,d⟩
    exact s.local_affine hu w np n b ((s.open_time.eventually_mem hu).mono d)
  exact Parallelogram.affine

theorem Parallelogram.symmetry (p : Parallelogram m I q v) :
    ∃ σ : Equiv.Perm Label, (∀ i, σ i ≠ i) ∧ (∀ i, m (σ i)=m i) ∧
      ∀ t ∈ I, ∀ i j, len (q t (σ i)-q t (σ j)) = len (q t i-q t j) := by
  obtain ⟨i,j,k,l,r,a,b,h⟩ := p
  refine ⟨opposite i j k l,?_,r.masses a b,?_⟩
  · obtain ⟨d,g,z,f⟩ := r.values
    intro v
    rcases r.cases v with e|e|e|e <;> rw [e]
    · rw [d]; exact r.ik.symm
    · rw [g]; exact r.jl.symm
    · rw [z]; exact r.ik
    rw [f]; exact r.jl
  intro t ht u w
  have s := (r.negative _).mpr (h t ht).1 u w
  rw [s,move_length]

end Four

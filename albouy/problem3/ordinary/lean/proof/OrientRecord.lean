import OrientRead

/-! The reflection acts on polynomials of any degree, at every clock and every admissible state. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


open Sampled MvPolynomial

def letter (n : V ℝ) (i : Fin k) : Symbols → Sampled.Poly k
  | .inl j => bendPair n (fun l => X (some (i,Sum.inl l))) j
  | .inr (.inl j) => bendPair n (fun l => X (some (i,Sum.inr (Sum.inl l)))) j
  | .inr (.inr s) => X (some (i,Sum.inr (Sum.inr s)))

def transform (n : V ℝ) : Sampled.Poly k →+* Sampled.Poly k :=
  eval₂Hom C (fun j => j.elim (X none) (fun u => letter n u.1 u.2))

variable {Z : Fin k → Snapshot}

theorem letter_eval (n : V ℝ) (u : ∀ i, (Z i).1.apart) (t : ℝ) (i : Fin k) (j : Symbols) :
    eval (mark t Z) (letter n i j) =
      observe (relative (SpanSpace.flip n (Z i))) (symbols j) := by
  have v : (SpanSpace.flip n (Z i)).1.apart :=
    ⟨(mirror_injective n).ne (u i).1,(mirror_injective n).ne (u i).2.1,
      (mirror_injective n).ne (u i).2.2⟩
  rw [value v]
  rcases j with j|j|j|j <;>
    simp only [letter,bendPair_eval,Function.comp_def,eval_X,mark,Option.elim_some,
      value (u i),ScaleRay.raw,SpanSpace.flip,pair,one_mul,zero_mul,
      add_zero] <;> rw [←pair,distances]

theorem record (n : V ℝ) (u : ∀ i, (Z i).1.apart) (t : ℝ) :
    (point t Z).comp (transform n) = point t (SpanSpace.flip n ∘ Z) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,transform,eval₂Hom_C,point,eval_C]
  intro j
  simp only [RingHom.comp_apply,transform,eval₂Hom_X',point]
  rcases j with _|⟨i,j⟩
  · simp only [Option.elim_none,eval_X,mark]
  rw [Option.elim_some,eval_X]
  exact letter_eval n u t i j

end
end Three.Orient

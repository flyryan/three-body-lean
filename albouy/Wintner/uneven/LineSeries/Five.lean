module

public import LineSeries.Candidates

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {μ X : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F} {d : Seed A}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)
local notation "deg" => (prime (FieldAt A))

def Five (K : Type) [Field K] [CharP K 67] : Prop :=
  Possible K 34 14 0 False ∨ Possible K 34 52 0 False ∨
  Possible K 0 10 51 True ∨ Possible K 0 38 26 True ∨ Possible K 0 56 40 True

/-- Every admissible real moving diagram gives a projective point in one of
the five branches, including when either scale becomes zero in the residue field. -/
theorem five {δ : ℝ} (c : Family μ j₂ j₃ l a b δ t p g) (bal : Balanced μ j₂ j₃ l)
    (s : GridAt A μ X₀ l) : Five (FieldAt A) := by
  obtain ⟨a',t₁,p₁,g₁,q,u,v⟩:=c.normal bal s
  have flat {i j : F} (r : Red A t₁ i) (w : Red A p₁ j) (h : b=0) :
      Possible (FieldAt A) 0 i j True := by
    have f:=candidate u bal s (show Red A b 0 by rw [h];exact .zero) r w
      (Or.inl h) (fun _=>rfl)
    simpa only [h,eq_self] using f
  have half {i : F} (r : Red A t₁ i) (h : b=1/2)
      (k : bend X₀ (EqualStep.shape 1 t₁) (gravity μ X₀)=0) :
      Possible (FieldAt A) 34 i 0 False := by
    have z : Red A b 34 := by
      rw [h,show (34:F)=1/2 by decide +kernel]
      exact Red.one.div (Red.nat 2) (by decide)
    have f:=candidate u bal s z r Red.zero (.inr ⟨h,rfl,k⟩) (by norm_num [h])
    norm_num [h] at f
    exact f
  rcases u.choices bal s v with ⟨z,k,r|r⟩|⟨z,⟨r,w⟩|⟨r,w⟩|⟨r,w⟩⟩
  · exact .inl (half r z k)
  · exact .inr (.inl (half r z k))
  · exact .inr (.inr (.inl (flat r w z)))
  · exact .inr (.inr (.inr (.inl (flat r w z))))
  · exact .inr (.inr (.inr (.inr (flat r w z))))

end LineSeries

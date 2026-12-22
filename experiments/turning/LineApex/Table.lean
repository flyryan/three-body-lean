module

public import LineApex.Extract
public import LineRibbon.Conclusion

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-- Only five direction monomials are new. Keep every entry of the
earlier moment table at the same index. -/
def column : ℕ→Row Expr
  | 81 => triple (atom 281) (atom 283) (atom 293)
  | 108 => triple (atom 307) (atom 311) (atom 313)
  | 144 => triple (atom 317) (atom 331) (atom 337)
  | 192 => triple (atom 347) (atom 349) (atom 353)
  | 256 => triple (atom 359) (atom 367) (atom 373)
  | i => LineRibbon.column i

def plan : Plan := ⟨atom 5,0,0,atom 7,atom 11,atom 13,column⟩

def fetch {R : Type} [Zero R] (l : R) (m : LineRibbon.Table R) : ℕ→R
  | 281 => m 0 4 .first
  | 283 => m 0 4 .second
  | 293 => m 0 4 .third
  | 307 => m 2 3 .first
  | 311 => m 2 3 .second
  | 313 => m 2 3 .third
  | 317 => m 4 2 .first
  | 331 => m 4 2 .second
  | 337 => m 4 2 .third
  | 347 => m 6 1 .first
  | 349 => m 6 1 .second
  | 353 => m 6 1 .third
  | 359 => m 8 0 .first
  | 367 => m 8 0 .second
  | 373 => m 8 0 .third
  | i => LineRibbon.fetch l m i

def assign (s : Data) : Env
  | 5 => s.a
  | 7 => s.wide
  | 11 => s.high
  | i => fetch s.rate (LineRibbon.direct s) i

abbrev Entry := LineRibbon.Entry

def smallKeys := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373]

lemma live (p : ℕ) (h : p∈smallKeys) : p.Prime ∧ p≠2 ∧ p≠3 :=
  (show ∀ p ∈ smallKeys, Nat.Prime p ∧ p≠2 ∧ p≠3 by decide +kernel) p h

lemma letter (E : Env) (p : ℕ) (h : p∈smallKeys) : Pure E (atom p) (E p) := by
  intro a b
  obtain ⟨prime,j,k⟩:=live p h
  rw [eval_atom,read_prime _ prime]
  simp [edge,j,k]


end

end LineApex

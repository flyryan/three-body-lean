module

public import LineRibbon.Extract

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-- In the coordinates X,Y,MY the first two moment vectors are prescribed.
The third entry of the second moment vanishes by order five. -/
def column : ℕ→Row Expr
  | 1 => triple (-atom 13) 0 0
  | 2 => triple 0 0 1
  | 3 => triple (atom 17) (atom 19) (atom 23)
  | 4 => triple (atom 29) (atom 31) 0
  | 6 => triple (atom 37) (atom 41) (atom 43)
  | 8 => triple (atom 61) (atom 67) (atom 71)
  | 9 => triple (atom 47) (atom 53) (atom 59)
  | 12 => triple (atom 73) (atom 79) (atom 83)
  | 16 => triple (atom 113) (atom 127) (atom 131)
  | 18 => triple (atom 89) (atom 97) (atom 101)
  | 24 => triple (atom 137) (atom 139) (atom 149)
  | 27 => triple (atom 103) (atom 107) (atom 109)
  | 32 => triple (atom 181) (atom 191) (atom 193)
  | 36 => triple (atom 151) (atom 157) (atom 163)
  | 48 => triple (atom 197) (atom 199) (atom 211)
  | 54 => triple (atom 167) (atom 173) (atom 179)
  | 64 => triple (atom 233) (atom 239) (atom 241)
  | 72 => triple (atom 223) (atom 227) (atom 229)
  | 96 => triple (atom 251) (atom 257) (atom 263)
  | 128 => triple (atom 269) (atom 271) (atom 277)
  | _ => triple 0 0 0

def plan : Plan := ⟨atom 5,0,0,atom 7,atom 11,atom 13,column⟩

abbrev Table (R : Type) := ℕ→ℕ→Slot→R
def fetch {R : Type} [Zero R] (l : R) (m : Table R) : ℕ→R
  | 13 => l
  | 17 => m 0 1 .first
  | 19 => m 0 1 .second
  | 23 => m 0 1 .third
  | 29 => m 2 0 .first
  | 31 => m 2 0 .second
  | 37 => m 1 1 .first
  | 41 => m 1 1 .second
  | 43 => m 1 1 .third
  | 47 => m 0 2 .first
  | 53 => m 0 2 .second
  | 59 => m 0 2 .third
  | 61 => m 3 0 .first
  | 67 => m 3 0 .second
  | 71 => m 3 0 .third
  | 73 => m 2 1 .first
  | 79 => m 2 1 .second
  | 83 => m 2 1 .third
  | 89 => m 1 2 .first
  | 97 => m 1 2 .second
  | 101 => m 1 2 .third
  | 103 => m 0 3 .first
  | 107 => m 0 3 .second
  | 109 => m 0 3 .third
  | 113 => m 4 0 .first
  | 127 => m 4 0 .second
  | 131 => m 4 0 .third
  | 137 => m 3 1 .first
  | 139 => m 3 1 .second
  | 149 => m 3 1 .third
  | 151 => m 2 2 .first
  | 157 => m 2 2 .second
  | 163 => m 2 2 .third
  | 167 => m 1 3 .first
  | 173 => m 1 3 .second
  | 179 => m 1 3 .third
  | 181 => m 5 0 .first
  | 191 => m 5 0 .second
  | 193 => m 5 0 .third
  | 197 => m 4 1 .first
  | 199 => m 4 1 .second
  | 211 => m 4 1 .third
  | 223 => m 3 2 .first
  | 227 => m 3 2 .second
  | 229 => m 3 2 .third
  | 233 => m 6 0 .first
  | 239 => m 6 0 .second
  | 241 => m 6 0 .third
  | 251 => m 5 1 .first
  | 257 => m 5 1 .second
  | 263 => m 5 1 .third
  | 269 => m 7 0 .first
  | 271 => m 7 0 .second
  | 277 => m 7 0 .third
  | _ => 0

def direct (s : Data) : Table ℝ :=
  fun i j c=>s.obs c (fun u v=>u^i*v^j)

def assign (s : Data) : Env
  | 5 => s.a
  | 7 => s.wide
  | 11 => s.high
  | n => fetch s.rate (direct s) n

structure Entry (s : Data) : Prop where
  pitch : s.pitch=0
  slope : s.slope=0
  axis : direct s 0 0=triple (-s.rate) 0 0
  side : direct s 1 0=triple 0 0 1
  level : direct s 2 0 .third=0

def small (i : ℕ) := decide (i∈keys)
def smallKeys := [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277]

lemma live (p : ℕ) (h : p∈smallKeys) : p.Prime ∧ p≠2 ∧ p≠3 :=
  (show ∀ p ∈ smallKeys, Nat.Prime p ∧ p≠2 ∧ p≠3 by decide +kernel) p h

lemma letter (E : Env) (p : ℕ) (h : p∈smallKeys) : Pure E (atom p) (E p) := by
  intro a b
  obtain ⟨prime,j,k⟩:=live p h
  rw [eval_atom,read_prime _ prime]
  simp [edge,j,k]

lemma read_two (E : Env) (i j : ℕ) : study E (2^i*3^j)=fun u v=>u^i*v^j := by
  ext u v
  simpa only [mul_one,read_one,study] using
    edge_key E i j 1 u v (by decide) (by decide)

end

end LineRibbon

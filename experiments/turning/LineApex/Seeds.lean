module

public import LineApex.Table

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineRibbon (direct read_two)
open LineJet LineJet.Expr Finset


lemma pureZero (E : Env) : Pure E 0 0 := by
  intro a b
  rw [eval_nat,Nat.cast_zero]

lemma pureOne (E : Env) : Pure E 1 1 := by
  intro a b
  rw [eval_nat,Nat.cast_one]

variable {s : Data}

set_option maxHeartbeats 3500000 in
lemma Entry.exactAt (e : Entry s) (c : Slot) (k : ℕ) (h : k∈keys) :
    Pure (assign s) (column k c) (s.obs c (study (assign s) k)) := by
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show 1=2^0*3^0 by decide,read_two]
    change Pure (assign s) (column 1 c) (direct s 0 0 c)
    rw [e.axis]
    cases c
    · intro r d
      change val _ (-atom 13)= -s.rate
      rw [eval_neg,letter _ 13 (by decide)]
      rfl
    · exact pureZero _
    · exact pureZero _
  · rw [show 2=2^1*3^0 by decide,read_two]
    change Pure (assign s) (column 2 c) (direct s 1 0 c)
    rw [e.side]
    cases c
    · exact pureZero _
    · exact pureZero _
    · exact pureOne _
  · rw [show 3=2^0*3^1 by decide,read_two]
    change Pure (assign s) (column 3 c) (direct s 0 1 c)
    cases c
    · exact letter _ 17 (by decide)
    · exact letter _ 19 (by decide)
    · exact letter _ 23 (by decide)
  · rw [show 4=2^2*3^0 by decide,read_two]
    change Pure (assign s) (column 4 c) (direct s 2 0 c)
    cases c
    · exact letter _ 29 (by decide)
    · exact letter _ 31 (by decide)
    · rw [e.level]
      exact pureZero _
  · rw [show 6=2^1*3^1 by decide,read_two]
    change Pure (assign s) (column 6 c) (direct s 1 1 c)
    cases c
    · exact letter _ 37 (by decide)
    · exact letter _ 41 (by decide)
    · exact letter _ 43 (by decide)
  · rw [show 8=2^3*3^0 by decide,read_two]
    change Pure (assign s) (column 8 c) (direct s 3 0 c)
    cases c
    · exact letter _ 61 (by decide)
    · exact letter _ 67 (by decide)
    · exact letter _ 71 (by decide)
  · rw [show 9=2^0*3^2 by decide,read_two]
    change Pure (assign s) (column 9 c) (direct s 0 2 c)
    cases c
    · exact letter _ 47 (by decide)
    · exact letter _ 53 (by decide)
    · exact letter _ 59 (by decide)
  · rw [show 12=2^2*3^1 by decide,read_two]
    change Pure (assign s) (column 12 c) (direct s 2 1 c)
    cases c
    · exact letter _ 73 (by decide)
    · exact letter _ 79 (by decide)
    · exact letter _ 83 (by decide)
  · rw [show 16=2^4*3^0 by decide,read_two]
    change Pure (assign s) (column 16 c) (direct s 4 0 c)
    cases c
    · exact letter _ 113 (by decide)
    · exact letter _ 127 (by decide)
    · exact letter _ 131 (by decide)
  · rw [show 18=2^1*3^2 by decide,read_two]
    change Pure (assign s) (column 18 c) (direct s 1 2 c)
    cases c
    · exact letter _ 89 (by decide)
    · exact letter _ 97 (by decide)
    · exact letter _ 101 (by decide)
  · rw [show 24=2^3*3^1 by decide,read_two]
    change Pure (assign s) (column 24 c) (direct s 3 1 c)
    cases c
    · exact letter _ 137 (by decide)
    · exact letter _ 139 (by decide)
    · exact letter _ 149 (by decide)
  · rw [show 27=2^0*3^3 by decide,read_two]
    change Pure (assign s) (column 27 c) (direct s 0 3 c)
    cases c
    · exact letter _ 103 (by decide)
    · exact letter _ 107 (by decide)
    · exact letter _ 109 (by decide)
  · rw [show 32=2^5*3^0 by decide,read_two]
    change Pure (assign s) (column 32 c) (direct s 5 0 c)
    cases c
    · exact letter _ 181 (by decide)
    · exact letter _ 191 (by decide)
    · exact letter _ 193 (by decide)
  · rw [show 36=2^2*3^2 by decide,read_two]
    change Pure (assign s) (column 36 c) (direct s 2 2 c)
    cases c
    · exact letter _ 151 (by decide)
    · exact letter _ 157 (by decide)
    · exact letter _ 163 (by decide)
  · rw [show 48=2^4*3^1 by decide,read_two]
    change Pure (assign s) (column 48 c) (direct s 4 1 c)
    cases c
    · exact letter _ 197 (by decide)
    · exact letter _ 199 (by decide)
    · exact letter _ 211 (by decide)
  · rw [show 54=2^1*3^3 by decide,read_two]
    change Pure (assign s) (column 54 c) (direct s 1 3 c)
    cases c
    · exact letter _ 167 (by decide)
    · exact letter _ 173 (by decide)
    · exact letter _ 179 (by decide)
  · rw [show 64=2^6*3^0 by decide,read_two]
    change Pure (assign s) (column 64 c) (direct s 6 0 c)
    cases c
    · exact letter _ 233 (by decide)
    · exact letter _ 239 (by decide)
    · exact letter _ 241 (by decide)
  · rw [show 72=2^3*3^2 by decide,read_two]
    change Pure (assign s) (column 72 c) (direct s 3 2 c)
    cases c
    · exact letter _ 223 (by decide)
    · exact letter _ 227 (by decide)
    · exact letter _ 229 (by decide)
  · rw [show 81=2^0*3^4 by decide,read_two]
    change Pure (assign s) (column 81 c) (direct s 0 4 c)
    cases c
    · exact letter _ 281 (by decide)
    · exact letter _ 283 (by decide)
    · exact letter _ 293 (by decide)
  · rw [show 96=2^5*3^1 by decide,read_two]
    change Pure (assign s) (column 96 c) (direct s 5 1 c)
    cases c
    · exact letter _ 251 (by decide)
    · exact letter _ 257 (by decide)
    · exact letter _ 263 (by decide)
  · rw [show 108=2^2*3^3 by decide,read_two]
    change Pure (assign s) (column 108 c) (direct s 2 3 c)
    cases c
    · exact letter _ 307 (by decide)
    · exact letter _ 311 (by decide)
    · exact letter _ 313 (by decide)
  · rw [show 128=2^7*3^0 by decide,read_two]
    change Pure (assign s) (column 128 c) (direct s 7 0 c)
    cases c
    · exact letter _ 269 (by decide)
    · exact letter _ 271 (by decide)
    · exact letter _ 277 (by decide)
  · rw [show 144=2^4*3^2 by decide,read_two]
    change Pure (assign s) (column 144 c) (direct s 4 2 c)
    cases c
    · exact letter _ 317 (by decide)
    · exact letter _ 331 (by decide)
    · exact letter _ 337 (by decide)
  · rw [show 192=2^6*3^1 by decide,read_two]
    change Pure (assign s) (column 192 c) (direct s 6 1 c)
    cases c
    · exact letter _ 347 (by decide)
    · exact letter _ 349 (by decide)
    · exact letter _ 353 (by decide)
  · rw [show 256=2^8*3^0 by decide,read_two]
    change Pure (assign s) (column 256 c) (direct s 8 0 c)
    cases c
    · exact letter _ 359 (by decide)
    · exact letter _ 367 (by decide)
    · exact letter _ 373 (by decide)

lemma includes {k : ℕ} (h : accepts k=true) : k∈keys := by
  simp only [accepts,Bool.or_eq_true,beq_iff_eq,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma Entry.rows (e : Entry s) : Rows (assign s) plan s := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,Entry.exactAt e⟩
  · exact letter _ 5 (by decide)
  · rw [e.pitch]
    exact pureZero _
  · rw [e.slope]
    exact pureZero _
  · exact letter _ 7 (by decide)
  · exact letter _ 11 (by decide)
  · exact letter _ 13 (by decide)
  · intro i k h
    exact Entry.exactAt e i k (includes h)

end

end LineApex

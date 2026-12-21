module

public import LineRecast.Cross

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


/-- An integer straight-line computation of the two coefficient tests. -/
def words {R : Type} [Mul R] (one : R) (v : ℕ→R) : List ℕ→R
  | [] => one
  | i::l => v i*words one v l

variable {R : Type} [Zero R] [Add R] [Sub R] [Mul R]


def code (unit : R) (C : ℤ→R) (q : R) (v : ℕ→R) (k : ℕ) : Form→R
  | [] => 0
  | (z,l)::t => C z*repeatMul unit q (k-(l.filter heavy).length)*words unit v l+
      code unit C q v k t

def run (C : ℤ→R) (b : Bench R) (last : Bool) : Sample R :=
  let e:=code b.one C b.gain b.value
  let a:=if last then a10 else a9
  let g:=if last then b10 else b9
  let h:=if last then c10 else c9
  let l:=if last then d10 else d9
  let m:=if last then e10 else e9
  ⟨e 0 s7,e 1 b7,e 0 v8,e 1 f8,e 0 u8,e 0 a,e 1 g,e 2 h,e 0 l,
   e 1 m,if last then e 0 f10 else 0⟩

def initial (m : Sample R) :=
  m.c₀*(m.b*m.b)-m.c₁*m.b*m.s+m.c₂*(m.s*m.s)
def mixed (m : Sample R) := m.c₄*m.s-m.c₃*m.b
def cross (m : Sample R) := m.b*m.v-m.f*m.s
def small (m : Sample R) := m.u*initial m+mixed m*cross m
def full (m : Sample R) := m.u*small m+m.c₅*(cross m*cross m)

/-- The ordinary algebraic test. -/
def Rules (C : ℤ→R) (b : Bench R) :=
  small (run C b false)=0 ∧ full (run C b true)=0

section Ring
variable {A : Type} [CommRing A]

lemma times_eq (a : A) (n : ℕ) : repeatMul 1 a n=a^n := by
  induction n <;> simp [repeatMul,pow_succ, *]

lemma words_eq (v : ℕ→A) (l : List ℕ) : words 1 v l=(l.map v).prod := by
  induction l <;> simp [words, *]

lemma code_eq (q : A) (v : ℕ→A) (k : ℕ) (f : Form) :
    code 1 Int.cast q v k f=weigh q v k f := by
  induction f with
  | nil=>rfl
  | cons b t ih=>
    obtain ⟨_,_⟩:=b
    rw [code,weigh,times_eq,words_eq,ih]

lemma first_row (b : Bench A) (h : b.one=1) :
    run Int.cast b false=nine b.gain b.value := by
  simp only [run,h,code_eq,Bool.false_eq_true,↓reduceIte]
  rfl

lemma last_row (b : Bench A) (h : b.one=1) :
    run Int.cast b true=ten b.gain b.value := by
  simp only [run,h,code_eq,↓reduceIte]
  rfl

lemma rules (b : Bench A) (h : b.one=1) : Rules Int.cast b ↔
    (nine b.gain b.value).short=0 ∧ (ten b.gain b.value).long=0 := by
  rw [Rules,first_row b h,last_row b h]
  simp only [small,initial,mixed,cross,full,Sample.short,Sample.long,Sample.leading,
    Sample.slope,Sample.delta,pow_two]

end Ring

end

end LineRecast

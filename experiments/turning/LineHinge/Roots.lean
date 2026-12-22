module

public import LineHinge.Four

@[expose] public section
namespace LineHinge
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries

open LinePack

def pin (m : Proof) (i j : ℤ) :=
  let x:=atom row 1 1
  limited m (entries (scalar row i) x (scalar row 1)) (x-scalar row j) 22

set_option maxHeartbeats 6500000
set_option maxRecDepth 6600

lemma cert0 : pin at0 0 (-8)=true := by decide +kernel
lemma cert1 : pin at1 1 3=true := by decide +kernel
lemma cert2 : pin at2 2 4=true := by decide +kernel
lemma cert35 : pin at35 35 14=true := by decide +kernel

lemma certPole :
    limited toward (entries (atom row 1 1) (scalar row 1) 0)
      (atom row 1 1 - scalar row 1) 40=true := by decide +kernel

variable {K : Type} [Field K] [CharP K 67]

lemma exact_root {m : Proof} {i j : ℤ} (g : pin m i j=true)
    {y : K} (w : Satisfies (i:K) y 1) : y=(j:K) := by
  let x:=only_var (s:=row) y rfl
  exact sub_eq_zero.mp ((transfer (sound_cast i) x sound_one w).close
    (x.sub (sound_cast j)) (p:=m) (n:=22) g)

theorem finite {x y : K} (h : Satisfies x y 1) :
    (x=0 ∧ y= -8) ∨ (x=1 ∧ y=3) ∨ (x=2 ∧ y=4) ∨ (x=35 ∧ y=14) := by
  rcases cases4 h with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,by simpa using exact_root cert0 (y:=y) (by simpa using h)⟩
  · exact .inr (.inl ⟨rfl,by simpa using exact_root cert1 (y:=y) (by simpa using h)⟩)
  · exact .inr (.inr (.inl ⟨rfl,by simpa using exact_root cert2 (y:=y) (by simpa using h)⟩))
  · exact .inr (.inr (.inr ⟨rfl,by simpa using exact_root cert35 (y:=y) (by simpa using h)⟩))

theorem pole_root {a : K} (h : Satisfies a 1 0) : a=1 := by
  have x:=only_var (s:=row) a rfl
  exact sub_eq_zero.mp ((transfer x sound_one (zero row [a]) h).close
    (x.sub sound_one) (p:=toward) (n:=40) certPole)

end

end LineHinge

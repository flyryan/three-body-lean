module

public import LineRecast.Finite

@[expose] public section
namespace LineRecast
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon


open LinePack

def site0 : Proof := ⟨
  [(0,12),(1,27),(2,12),(3,65),(4,39),(5,39),(6,38),
   (7,21),(8,20),(9,2),(10,14),(11,33)],
  [(0,15)],
  []⟩

def site2 : Proof := ⟨
  [(0,25),(1,11),(2,64),(4,54),(5,46),(6,58),(7,46),
   (8,57),(9,15),(10,6),(11,38)],
  [(0,57)],
  []⟩

def site4 : Proof := ⟨
  [(0,42),(1,64),(2,23),(3,51),(4,65),(5,18),(6,66),
   (7,26),(8,22),(9,30),(10,58),(11,41)],
  [(0,10)],
  []⟩

def site60 : Proof := ⟨
  [(0,13),(1,9),(2,51),(3,44),(4,50),(5,56),(6,7),
   (7,66),(8,6),(9,5),(10,50),(11,22)],
  [(0,9)],
  []⟩

def unbounded : Proof := ⟨
  [(0,16),(1,50),(2,53),(4,23),(5,57),(6,5),(7,16),
   (8,10),(9,36),(10,37),(11,4)],
  [(0,39)],
  []⟩

def whereAt (m : Proof) (b : Bool) (i j : ℤ) :=
  let x:=atom row 1 1
  limited m (values b (scalar row i) x (scalar row 1)) (x-scalar row j) 22

set_option maxHeartbeats 4000000
set_option maxRecDepth 5500

theorem check_site0 : whereAt site0 false (0) (-8)=true := by decide +kernel
theorem check_site2 : whereAt site2 false (2) (3)=true := by decide +kernel
theorem check_site4 : whereAt site4 false (4) (-8)=true := by decide +kernel
theorem check_site60 : whereAt site60 false (-7) (23)=true := by decide +kernel
theorem check_unbounded : whereAt unbounded true (0) (7)=true := by decide +kernel

variable {K : Type} [Field K] [CharP K 67]

lemma exact_at {m : Proof} {i j : ℤ} {b : Bool} (g : whereAt m b i j=true)
    {y : K} (w : Pass b (i:K) y 1) : y=(j:K) := by
  let x:=only_var (s:=row) y rfl
  exact sub_eq_zero.mp ((fit (sound_cast i) x sound_one w).close
    (x.sub (sound_cast j)) (p:=m) (n:=22) g)

theorem finite_chart {x y : K} (h : Pass false x y 1) :
    (x=0 ∧ y= -8) ∨ (x=2 ∧ y=3) ∨ (x=4 ∧ y= -8) ∨ (x= -7 ∧ y=23) := by
  rcases roots h with rfl|rfl|rfl|rfl
  · exact .inl ⟨rfl,by simpa using exact_at check_site0 (y:=y) (by simpa using h)⟩
  · exact .inr (.inl ⟨rfl,by simpa using exact_at check_site2 (y:=y) (by simpa using h)⟩)
  · exact .inr (.inr (.inl ⟨rfl,by simpa using exact_at check_site4 (y:=y) (by simpa using h)⟩))
  · exact .inr (.inr (.inr ⟨rfl,by simpa using exact_at check_site60 (y:=y) (by simpa using h)⟩))

theorem other_chart {y : K} (h : Pass true 0 y 1) : y=7 := by
  simpa using exact_at check_unbounded (y:=y) (by simpa using h)

theorem both_poles (K : Type) [Field K] [CharP K 67] : ¬ Pass (K:=K) true 0 1 0 := by
  intro h
  have f:=fit (zero row [ (1:K) ]) sound_one (zero row [(1:K)]) h
  have k : verify 2 (scalar row 1 - scalar row (21)* (values true 0 (scalar row 1) 0).six)
      =true := by decide +kernel
  exact one_ne_zero ((sound_one (s:=row) (X:=[(1:K)])).same
    (((sound_cast (21)).mul f.six).congr (by simp)) k)

end

end LineRecast

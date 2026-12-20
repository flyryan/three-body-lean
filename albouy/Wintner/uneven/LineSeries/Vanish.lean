module

public import LineSeries.Stable

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {a b e : R} {K W B Z Y : Pairs R} {X U V T : Vec R}

lemma bracket_add₁ (A B C D : Vec R) : bracket (A+B) C D = bracket A C D + bracket B C D := by
  simp only [bracket,LineGuard.slice_add,Horizon.tri_add₁]

lemma bracket_dup (A B : Vec R) : bracket A A B=0 := by
  rw [bracket_anti,swapped,neg_zero]

variable {D : Vec R}

set_option maxHeartbeats 1000000 in
lemma Tube.volume (p : Tube e X T U) (q : Tube e X T V) (s : Tube e X T D) :
    e^3 ∣ bracket U V D := by
  obtain ⟨r1,s1,u1,rfl⟩:=p
  obtain ⟨r2,s2,u2,rfl⟩:=q
  obtain ⟨r3,s3,u3,rfl⟩:=s
  refine ⟨
    r1*s2*bracket X T u3+
    r1*s3*bracket X u2 T+
    r1*e*bracket X u2 u3+
    s1*r2*bracket T X u3+
    s1*r3*bracket T u2 X+
    s1*e^2*bracket T u2 u3+
    r2*s3*bracket u1 X T+
    r2*e*bracket u1 X u3+
    s2*r3*bracket u1 T X+
    s2*e^2*bracket u1 T u3+
    r3*e*bracket u1 u2 X+
    s3*e^2*bracket u1 u2 T+
    e^3*bracket u1 u2 u3, ?_⟩
  simp only [bracket_add₁,bracket_add₂,bracket_add₃,bracket_scale₁,bracket_scale₂,
    bracket_scale₃,bracket_dup,swapped,swapped']
  ring

lemma flat_volume (p : Tube e X 0 U) (q : Small e V) (s : Tube e X 0 D) :
    e^3 ∣ bracket U V D := by
  obtain ⟨r₁,s₁,u₁,rfl⟩:=p
  obtain ⟨u₂,rfl⟩:=q
  obtain ⟨r₃,s₃,u₃,rfl⟩:=s
  refine ⟨r₁*bracket X u₂ u₃+r₃*bracket u₁ u₂ X+e^2*bracket u₁ u₂ u₃,?_⟩
  simp only [smul_zero,add_zero,bracket_add₁,bracket_add₃,bracket_scale₁,
    bracket_scale₂,bracket_scale₃,swapped]
  ring

variable {flat : Prop}

lemma Protected.cube (o : Order d e T flat) (h : Protected d e T flat q)
    (i j k : ℕ) : e^3 ∣ bracket (q.body .long i) (q.body .side j) (q.body .top k) := by
  have p:=h.col .long i
  have y:=h.col .side j
  have z:=h.col .top k
  simp only [Cover,reduceCtorEq,and_false,ite_false,and_true] at p y z
  by_cases t : flat
  · rw [ite_eq_left t] at y
    rw [o.slide t] at p z
    exact flat_volume p y z
  · rw [ite_eq_right t] at y
    exact p.volume y z

theorem Order.cube (o : Order d e T flat) (n : ℕ) : e^3 ∣ output d n := by
  rw [output,measure_eq,volAt]
  exact Finset.dvd_sum fun _ _=>Finset.dvd_sum fun _ _=>
    Protected.cube o (Protected.run_at o _) _ _ _

end LineSeries

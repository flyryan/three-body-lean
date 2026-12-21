module

public import LineLanes.Support

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ} {A : Type} [AddCommGroup A]


def exact31 (n a : ℕ) : Bool :=
  let q:=a/31
  31*q == a && passes 65535 n q

def targets (n a i : ℕ) := exact31 n (a+30*base^i)

variable {φ : ℕ → A}

lemma exact31_ok (m : Killed φ) (h : exact31 n a=true) :
    Packet φ (31*65535) a 0 := by
  obtain ⟨eq,h⟩:=Bool.and_eq_true _ _ |>.mp h
  obtain ⟨x,_,l⟩:=read_bounds (by decide : 65535<base) h
  refine ⟨C 31*read n (a/31),l.scale _,?_,?_⟩
  · rw [eval_mul,eval_C,x]
    exact eq_of_beq eq
  rw [multiple,m.all]

lemma hit (m : Killed φ) (h : Packet φ k a 0) (u : k≤1200000) (v : targets n a j=true) :
    φ j=0 := by
  have t:=(h.plus (Packet.coeff φ 30 j)).equal (exact31_ok m v)
    (by unfold base;omega) (by decide) rfl
  rw [zero_add] at t
  have r:=m j
  rw [show (31:ℕ)=30+1 by rfl,add_smul,t,zero_add,one_smul] at r
  exact r

end LineLanes

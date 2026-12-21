module

public import LineLanes.Unit

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ} {A : Type} [AddCommGroup A]


variable {φ : ℕ → A}

/-- A table has a base equation and a list of monomial shifts.
The witness supplies one five-bit multiplier per shift. -/
abbrev Row := ℕ × List ℕ

def allows (φ : ℕ → A) (r : Row) :=
  ∀ i∈r.2, Packet φ 31 (r.1 * base^i) 0

def gather : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i::tail, v => ((v%32) <<< (24*i)) + gather tail (v/32)

lemma gather_ok {s : List ℕ} (h : allows φ (a,s)) (v : ℕ) :
    Packet φ (s.length * 961) (a * gather s v) 0 := by
  induction s generalizing v with
  | nil => simpa [gather] using Packet.zero φ
  | cons i s ih =>
    have t:=(h i (by simp)).times (v%32)
    have u:=ih (fun j g=>h j (List.mem_cons_of_mem _ g)) (v/32)
    have w:=t.plus u
    rw [smul_zero,zero_add] at w
    rw [gather,Nat.shiftLeft_eq, pow_mul,mul_add,
      show a * (v % 32 * (2^24)^i) = v%32*(a*base^i) by unfold base;ring]
    apply w.raise
    simp only [List.length_cons]
    omega

def width : List Row → ℕ
  | [] => 0
  | r::rs => r.2.length*961+width rs

def total : List Row → List ℕ → ℕ
  | r::rs,v::vs => r.1 * gather r.2 v + total rs vs
  | _,_ => 0

lemma total_ok {rs : List Row} (h : ∀ r∈rs, allows φ r) (v : List ℕ) :
    Packet φ (width rs) (total rs v) 0 := by
  induction rs generalizing v with
  | nil => simpa [total,width] using Packet.zero φ
  | cons r rs ih =>
    cases v with
    | nil => exact (Packet.zero φ).raise (Nat.zero_le _)
    | cons v vs =>
      have t:=gather_ok (a:=r.1) (s:=r.2) (h r (by simp)) v
      have u:=ih (fun j g=>h j (List.mem_cons_of_mem _ g)) vs
      simpa only [width,total,zero_add] using t.plus u

theorem check (m : Killed φ) {rs : List Row} (h : ∀ r∈rs, allows φ r) (c : width rs ≤ 1200000)
    (v : List ℕ) (g : targets n (total rs v) j = true) : φ j=0 :=
  hit m (total_ok h v) c g

end LineLanes

module

public import LineLanes.Equation
public import LineLanes.Lift

@[expose] public section
namespace LineLanes
open Polynomial
variable {a b k n j : ℕ}


abbrev Bundle := Equation × List ℕ

def table (s : List Bundle) : List Row :=
  s.map fun p => (code p.1,p.2)

def solves {K : Type} [Field K] (x : ℕ → K) (s : List Bundle) :=
  ∀ p∈s, ∀ j∈p.2, value x j p.1=0

def good (s : List Bundle) := s.all (fun p => ordered 0 p.1)

def clean (s : List Row) (D : ℕ) (keys : List ℕ) :=
  ∀ {A : Type} [AddCommGroup A] {x : ℕ → A}, Killed x →
    (∀ r∈s, allows x r) → D ≤ 1200000 → ∀ j∈keys, x j=0

abbrev Column := ℕ × List ℕ

def boxes (n : ℕ) (s : List Row) (u : List Column) : Bool :=
  u.all (fun c => targets n (total s c.2) c.1)

lemma proof {s : List Row} {u : List Column} {keys : List ℕ}
    (same : u.map Prod.fst = keys) (yes : boxes n s u=true) :
    clean s (width s) keys := by
  subst keys
  intro A _ x hx h hw j g
  obtain ⟨c,hc,rfl⟩:=List.mem_map.mp g
  exact check hx h hw c.2 (List.all_eq_true.mp yes c hc)

lemma clean.join {s : List Row} {d : ℕ} {i j : List ℕ}
    (f : clean s d i) (g : clean s d j) : clean s d (i++j) := by
  intro A _ x hx h hw a ha
  rcases List.mem_append.mp ha with q|q
  · exact f hx h hw a q
  exact g hx h hw a q

theorem transfer {K : Type} [Field K] [CharZero K] {s : List Bundle} {keys : List ℕ} {t : List Row}
    (ok : good s=true) (eq : table s=t) (w : width t ≤ 1200000)
    (c : clean t (width t) keys) {x : ℕ → K} (h : solves x s)
    (g : ∀ j, j ∉ keys → x j=0) (j : ℕ) : x j=0 := by
  apply detect x keys g _ j
  intro A _ f m
  apply c m _ w
  intro r hr
  rw [←eq] at hr
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hr
  intro i hi
  apply encoded m (List.all_eq_true.mp ok p hp)
  rw [value_map,h p hp i hi,map_zero]

end LineLanes

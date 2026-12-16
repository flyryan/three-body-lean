module

public import ThreeBody.SpaceRarityLift

/-! # Integer polynomial identities for checking a whole residue strip -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place
namespace Strip

/-- Ascending powers of the argument, with no normalization required. -/
abbrev Row := List ℤ

abbrev Rows := List Row

variable {S : Type} [CommRing S]

def evaluate (x : S) : Row → S
  | [] => 0
  | a::l => (a:S)+x*evaluate x l

def surface (t r : S) : Rows → S
  | [] => 0
  | a::l => evaluate r a + t*surface t r l

def plus : Row → Row → Row
  | [],b => b
  | a::l,[] => a::l
  | a::l,b::m => (a+b) :: plus l m

def times (a : ℤ) (m : Row) : Row := m.map (fun b => a*b)

def prod : Row → Row → Row
  | [],_ => []
  | a::l,m => plus (times a m) (0::prod l m)

def slice (r : ℕ) (A : Rows) : Row := A.map (evaluate (r:ℤ))

lemma map_evaluate {K : Type} [CommRing K] (φ : S →+* K) (x : S) (l : Row) :
    φ (evaluate x l)=evaluate (φ x) l := by
  induction l with
  | nil => exact map_zero _
  | cons a l ih => rw [evaluate,map_add,map_intCast,map_mul,ih,evaluate]

lemma evaluate_slice (x : S) (r : ℕ) (A : Rows) :
    evaluate x (slice r A)=surface x (r:S) A := by
  unfold slice
  induction A with
  | nil => rfl
  | cons a l ih =>
    have hm := map_evaluate (Int.castRingHom S) (r:ℤ) a
    rw [map_natCast] at hm
    rw [List.map_cons,evaluate,ih,surface]
    exact congrArg (· + x * surface x (r:S) l) hm

lemma evaluate_plus (x : S) (l m : Row) :
    evaluate x (plus l m)=evaluate x l + evaluate x m := by
  induction l generalizing m with
  | nil => rw [plus,evaluate,zero_add]
  | cons a l ih =>
    cases m with
    | nil => rw [plus,show evaluate x []=0 from rfl,add_zero]
    | cons b m =>
      simp only [plus,evaluate,Int.cast_add,ih]
      ring

lemma evaluate_times (x : S) (a : ℤ) (l : Row) :
    evaluate x (times a l)=a*evaluate x l := by
  unfold times
  induction l with
  | nil => rw [List.map_nil,evaluate,mul_zero]
  | cons b l ih =>
    rw [List.map_cons,evaluate,Int.cast_mul,ih,evaluate]
    ring

lemma evaluate_prod (x : S) (l m : Row) :
    evaluate x (prod l m)=evaluate x l * evaluate x m := by
  induction l with
  | nil => rw [prod,evaluate,zero_mul]
  | cons a l ih =>
    rw [prod,evaluate_plus,evaluate_times,evaluate,Int.cast_zero,zero_add,ih,evaluate]
    ring

def check (p : ℕ) (l : Row) : Bool := l.all fun a => a%(p:ℤ)==0

theorem check_ok {p : ℕ} [CharP S p] {l : Row} (h : check p l) (x : S) :
    evaluate x l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [check,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    have ha : (a:S)=0 := (CharP.intCast_eq_zero_iff S p a).mpr (Int.dvd_of_emod_eq_zero h.1)
    rw [evaluate,ha,ih h.2,mul_zero,zero_add]

end Strip
end Place

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

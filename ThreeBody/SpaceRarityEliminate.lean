module

public import ThreeBody.SpaceRarityDouble

/-! # Integer certificates for a multiple root -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Place.Strip

def collect : Rows → Rows → Rows
  | [],b => b
  | a::l,[] => a::l
  | a::l,b::m => plus a b :: collect l m

def cross : Rows → Rows → Rows
  | [],_ => []
  | a::l,m => collect (m.map (prod a)) ([]::cross l m)

def empty (s : Rows) := s.all fun l => l.all fun x => x==0

def check_identity (f g u v : Rows) (minus : Row) :=
  empty (collect [minus] (collect (cross f u) (cross g v)))

variable {S : Type} [CommRing S]

lemma surface_collect (t r : S) (l m : Rows) :
    surface t r (collect l m)=surface t r l+surface t r m := by
  induction l generalizing m with
  | nil => rw [collect,surface,zero_add]
  | cons a l ih =>
    cases m with
    | nil => rw [collect,show surface t r []=0 from rfl,add_zero]
    | cons b m =>
      rw [collect,surface,evaluate_plus,ih,surface,surface]
      ring

lemma surface_scalar (t r : S) (a : Row) (m : Rows) :
    surface t r (m.map (prod a))=evaluate r a * surface t r m := by
  induction m with
  | nil => rw [List.map_nil,surface,mul_zero]
  | cons b m ih =>
    rw [List.map_cons,surface,evaluate_prod,ih,surface]
    ring

lemma surface_cross (t r : S) (l m : Rows) :
    surface t r (cross l m)=surface t r l*surface t r m := by
  induction l with
  | nil => rw [cross,surface,zero_mul]
  | cons a l ih =>
    rw [cross,surface_collect,surface_scalar,surface,evaluate,ih,surface]
    ring

lemma surface_empty (t r : S) {l : Rows} (h : empty l) : surface t r l=0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [empty,List.all_cons,Bool.and_eq_true] at h
    rw [surface,ih h.2,mul_zero,add_zero]
    have ha := h.1
    clear h
    induction a with
    | nil => rfl
    | cons x a j =>
      simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at ha
      rw [evaluate,ha.1,Int.cast_zero,j ha.2,mul_zero,add_zero]

theorem identity_ok {f g u v : Rows} {minus : Row} (h : check_identity f g u v minus)
    {t r : S} (hf : surface t r f=0) (hg : surface t r g=0) :
    evaluate r minus=0 := by
  have he := surface_empty t r h
  rw [surface_collect,surface_collect,surface_cross,surface_cross,hf,hg,
    zero_mul,zero_mul,zero_add,add_zero,surface,surface,mul_zero,add_zero] at he
  exact he

def diff (rows : Rows) (i : ℕ := 1) : Rows :=
  match rows with
  | [] => []
  | a::l => times (i:ℤ) a :: diff l (i+1)

lemma surface_diff (r t : ℝ) (l : Rows) (i : ℕ) :
    HasDerivAt (fun x => x^(i+1)*surface x r l) (t^i*surface t r (diff l (i+1))) t := by
  induction l generalizing i with
  | nil =>
    simpa [surface,diff] using (hasDerivAt_const (x:=t) (c:=(0:ℝ)))
  | cons a l ih =>
    have h := (((hasDerivAt_id' t).pow (i+1)).mul_const (evaluate r a)).add (ih (i+1))
    convert h using 1
    · ext x
      simp only [Pi.add_apply,Pi.pow_apply,surface,pow_succ x (i+1)]
      ring
    rw [diff,surface,evaluate_times,Int.cast_natCast,Nat.add_sub_cancel]
    ring

lemma surface_deriv (r t : ℝ) (a : Row) (l : Rows) :
    HasDerivAt (fun x => surface x r (a::l)) (surface t r (diff l)) t := by
  simpa [surface] using (surface_diff r t l 0).const_add (evaluate r a)

end Place.Strip

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution

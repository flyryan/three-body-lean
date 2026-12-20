import RulerTrace

/-! A derivation which scales a nonzero coordinate makes it transcendental over the constants of that derivation. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {E : Type} [Field E] {c : ℝ →+* E} {D F : E → E} {q u v : Idx → E}


open Polynomial
def Joint (K : Subring E) (z w a b : E) :=
  ∃ p : K[X], eval₂ K.subtype z p=a ∧ eval₂ K.subtype w p=b

namespace Joint
variable {K : Subring E} {z w a b s t : E}

lemma const (l : a∈K) : Joint K z w a a :=
  ⟨C ⟨a,l⟩,eval₂_C _ _,eval₂_C _ _⟩
lemma pair : Joint K z w z w := ⟨X,eval₂_X _ _,eval₂_X _ _⟩

lemma add (f : Joint K z w a b) (g : Joint K z w s t) : Joint K z w (a+s) (b+t) := by
  obtain ⟨p,x,y⟩ := f
  obtain ⟨q,u,v⟩ := g
  exact ⟨p+q,by rw [eval₂_add,x,u],by rw [eval₂_add,y,v]⟩

lemma mul (f : Joint K z w a b) (g : Joint K z w s t) : Joint K z w (a*s) (b*t) := by
  obtain ⟨p,x,y⟩ := f
  obtain ⟨q,u,v⟩ := g
  exact ⟨p*q,by rw [eval₂_mul,x,u],by rw [eval₂_mul,y,v]⟩

lemma special [CharZero E] (d : Law D) (m : D z≠0)
    (l : Joint d.ker z w a b) (e : a=0) : b=0 := by
  obtain ⟨p,i,j⟩ := l
  have q := Fibre.free_eval (j:=d.ker.subtype) (fun _ _ h => Subtype.ext h)
    d (fun r => r.property) m p (i.trans e)
  rwa [q,eval₂_zero,eq_comm] at j
end Joint

end
end Three.Stretch

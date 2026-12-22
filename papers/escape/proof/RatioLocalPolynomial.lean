import ApsisDiskFinal

/-! Leading terms at a hypothetical zero of a moving shape parameter. -/
namespace Three.RatioLocal
noncomputable section
open Polynomial RealPhase.Fibre
variable {E : Type*} [Field E] {D : E → E} {s x y a b c d : E}


structure Clock (D : E → E) (s : E) : Prop where
  law : Law D
  moves : D s=s
  nz : s≠0

def regular (G : Clock D s) (x a : E) :=
  ∃ p:Polynomial G.law.ker,
    eval₂ G.law.ker.subtype s p=x ∧ eval₂ G.law.ker.subtype 0 p=a

variable {G : Clock D s}

lemma regular.const (h : D a=0) : regular G a a :=
  ⟨C ⟨a,h⟩,eval₂_C _ _,eval₂_C _ _⟩

lemma regular.scale (G : Clock D s) : regular G s 0 :=
  ⟨X,eval₂_X _ _,eval₂_X _ _⟩

lemma regular.add (u : regular G x a) (v : regular G y b) : regular G (x+y) (a+b) := by
  obtain ⟨p,i,j⟩:=u
  obtain ⟨q,m,n⟩:=v
  exact ⟨p+q,by rw [eval₂_add,i,m],by rw [eval₂_add,j,n]⟩

lemma regular.sub (u : regular G x a) (v : regular G y b) : regular G (x-y) (a-b) := by
  obtain ⟨p,i,j⟩:=u
  obtain ⟨q,m,n⟩:=v
  exact ⟨p-q,by rw [eval₂_sub,i,m],by rw [eval₂_sub,j,n]⟩

lemma regular.mul (u : regular G x a) (v : regular G y b) : regular G (x*y) (a*b) := by
  obtain ⟨p,i,j⟩:=u
  obtain ⟨q,m,n⟩:=v
  exact ⟨p*q,by rw [eval₂_mul,i,m],by rw [eval₂_mul,j,n]⟩

lemma regular.diff (u : regular G x a) : regular G (D x) 0 := by
  obtain ⟨p,rfl,_⟩:=u
  refine ⟨derivative p*X,?_,by rw [eval₂_mul,eval₂_X,mul_zero]⟩
  rw [eval₂_mul,eval₂_X,eval_diff G.law (fun v=>v.property),G.moves]

lemma regular.zero [CharZero E] (u : regular G x a) (z : x=0) : a=0 := by
  obtain ⟨p,i,j⟩:=u
  have n:D s≠0:=G.moves.symm ▸ G.nz
  have h:=free_eval (j:=G.law.ker.subtype) Subtype.val_injective G.law (fun v=>v.property)
    n p (i.trans z)
  rw [←j,h,eval₂_zero]

end
end Three.RatioLocal

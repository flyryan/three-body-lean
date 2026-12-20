module

public import RealPatch.Embedding

@[expose] public section
noncomputable section
namespace RealPatch
open Set Filter Topology

open MvPolynomial
variable {α ι : Type}

/-- Polynomial tests in the selected observables survive simultaneously.
This uses only finite products of nonzero polynomials. -/
theorem generic_filter (w : α→ι→ℝ)
    (h : ∀ p : MvPolynomial ι ℚ, p≠0 → ∃ a, aeval (w a) p ≠ 0) :
    ∃ l : Ultrafilter α, ∀ p : MvPolynomial ι ℚ, p≠0 →
      ∀ᶠ a in l.toFilter, aeval (w a) p≠0 := by
  let G : Filter α :=
    { sets := {S | ∃ p : MvPolynomial ι ℚ, p≠0 ∧ ∀ a, aeval (w a) p≠0 → a∈S}
      univ_sets := ⟨1,one_ne_zero,fun a _=>mem_univ a⟩
      sets_of_superset := by
        rintro A B ⟨p,t,u⟩ k
        exact ⟨p,t,fun a z=>k (u a z)⟩
      inter_sets := by
        rintro A B ⟨p,t,u⟩ ⟨q,s,v⟩
        refine ⟨p*q,mul_ne_zero t s,?_⟩
        intro a z
        rw [map_mul] at z
        exact ⟨u a (left_ne_zero_of_mul z),v a (right_ne_zero_of_mul z)⟩ }
  have : G.NeBot := by
    rw [Filter.neBot_iff]
    intro e
    have g : ∅∈G:=by rw [e]; exact mem_bot
    obtain ⟨p,t,u⟩:=g
    obtain ⟨a,y⟩:=h p t
    exact u a y
  refine ⟨Ultrafilter.of G,fun p t=>?_⟩
  exact Ultrafilter.of_le G (show {a | aeval (w a) p≠0}∈G from ⟨p,t,fun _ k=>k⟩)

/-- A real evaluation defined on a subfield of the germ field. -/
structure Window (α : Type) where
  along : Ultrafilter α
  K : Subfield (Pool along)
  out : K →+* ℝ

namespace Window
variable (W : Window α)

def present (f : α→ℝ) := lift W.along f ∈ W.K

/-- A representative on the input set and its real value. -/
def sends (f : α → ℝ) (b : ℝ) :=
  ∃ a : W.K, lift W.along f=a.val ∧ W.out a=b

theorem value {f : α→ℝ} (h : W.present f) : ∃ b, W.sends f b :=
  ⟨_,⟨_,h⟩,rfl,rfl⟩

variable {W} {f g : α→ℝ} {a b : ℝ}

theorem sends.eq (h : W.sends f a) (k : W.sends g b) :
    a=b ↔ ∀ᶠ x in W.along.toFilter, f x=g x := by
  obtain ⟨r,p,rfl⟩:=h
  obtain ⟨s,q,rfl⟩:=k
  rw [←lift_eq,p,q,W.out.injective.eq_iff,Subtype.val_inj]

theorem sends.congr (h : W.sends f a) (e : ∀ᶠ x in W.along.toFilter,f x=g x) :
    W.sends g a := by
  obtain ⟨r,p,z⟩:=h
  exact ⟨r,(lift_eq.mpr e).symm.trans p,z⟩

theorem sends.matches (h : W.sends f a) (k : W.sends g b) (e : ∀ x,f x=g x) : a=b :=
  (h.eq k).mpr (Eventually.of_forall e)

theorem sends.add (h : W.sends f a) (k : W.sends g b) : W.sends (fun x=>f x+g x) (a+b) := by
  obtain ⟨r,p,rfl⟩:=h
  obtain ⟨s,q,rfl⟩:=k
  exact ⟨r+s,congrArg₂ (·+·) p q,map_add W.out _ _⟩

theorem sends.mul (h : W.sends f a) (k : W.sends g b) : W.sends (fun x=>f x*g x) (a*b) := by
  obtain ⟨r,p,rfl⟩:=h
  obtain ⟨s,q,rfl⟩:=k
  exact ⟨r*s,congrArg₂ (·*·) p q,map_mul W.out _ _⟩

theorem sends.neg (h : W.sends f a) : W.sends (fun x=> -f x) (-a) := by
  obtain ⟨r,p,rfl⟩:=h
  exact ⟨-r,congrArg Neg.neg p,map_neg W.out _⟩

theorem sends.sub (h : W.sends f a) (k : W.sends g b) : W.sends (fun x=>f x-g x) (a-b) := by
  obtain ⟨r,p,rfl⟩:=h
  obtain ⟨s,q,rfl⟩:=k
  exact ⟨r-s,congrArg₂ (·-·) p q,map_sub W.out _ _⟩

theorem sends.inv (h : W.sends f a) : W.sends (fun x=> (f x)⁻¹) a⁻¹ := by
  obtain ⟨r,p,rfl⟩:=h
  exact ⟨r⁻¹,congrArg Inv.inv p,map_inv₀ W.out _⟩

theorem sends.div (h : W.sends f a) (k : W.sends g b) : W.sends (fun x=>f x/g x) (a/b) := by
  obtain ⟨r,p,rfl⟩:=h
  obtain ⟨s,q,rfl⟩:=k
  exact ⟨r/s,congrArg₂ (·/·) p q,map_div₀ W.out _ _⟩

theorem sends.pow (h : W.sends f a) (n : ℕ) : W.sends (fun x=>f x^n) (a^n) := by
  obtain ⟨r,p,rfl⟩:=h
  exact ⟨r^n,congrArg (·^n) p,map_pow W.out _ _⟩

theorem zero (W : Window α) : W.sends (fun _=>0) 0 := ⟨0,rfl,map_zero _⟩

theorem one (W : Window α) : W.sends (fun _=>1) 1 := ⟨1,rfl,map_one _⟩

theorem nat (W : Window α) (n : ℕ) : W.sends (fun _=>n) n :=
  ⟨n,map_natCast (ground W.along) n,map_natCast W.out n⟩

theorem rat (W : Window α) (r : ℚ) : W.sends (fun _=>r) r :=
  ⟨r,map_ratCast (ground W.along) r,map_ratCast W.out r⟩

end Window

end RealPatch

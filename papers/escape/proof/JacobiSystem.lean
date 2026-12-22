import JacobiAttraction

/-! Newton's equations in mass-normalized Jacobi coordinates. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] 

structure System (E : Type) [Field E] where
  m : Data
  h : ℝ
  c : ℝ →+* E
  g : Mix E
  x : V E
  y : V E
  s : E
  r : I → E

namespace System
variable (S : System E)
abbrev a := S.g.dir
abbrev b := S.g.alt
def k (i) := S.c (S.m.coupling (Mix.edge i))
def side (i) := S.a i • S.x+S.b i • S.y
def field (t : I → E) :=
  total (fun i => pull (S.a i) (S.b i) (S.k i) (S.r i) (t i) S.x S.y)
def model (F : E → E) : Model E where
  x := shape S.x S.y S.s
  v := F ∘ shape S.x S.y S.s
  ρ := size S.x S.y
  K := size (F ∘ S.x) (F ∘ S.y)
  h := S.c S.h
  p i := point (S.a i) (S.b i)
  L i := scale (S.a i) (S.b i)
  k := S.k
  r := S.r

structure Newton [LinearOrder E] (F : E → E) : Prop where
  fit : S.g.Fits S.m S.c
  area : Area S.x S.y S.s
  time : Delta S.c F
  angular : S.x ×₃ (F ∘ S.x)+S.y ×₃ (F ∘ S.y)=0
  lengths : ∀ i, S.r i ^ 2=S.side i ⋆₃ S.side i
  positive : ∀ i, 0<S.r i
  energy : size (F ∘ S.x) (F ∘ S.y)=2*(S.c S.h+(S.model F).U)
  force₁ : F ∘ (F ∘ S.x)= -S.field S.a
  force₂ : F ∘ (F ∘ S.y)= -S.field S.b
end System

lemma positive [LinearOrder E] [IsStrictOrderedRing E] (c : ℝ →+* E) {a : ℝ}
    (p : 0<a) : 0<c a := by
  have n := (map_ne_zero_iff c c.injective).mpr (Real.sqrt_pos.mpr p).ne'
  simpa only [←map_pow,Real.sq_sqrt p.le] using sq_pos_of_ne_zero n

lemma factor_pos [LinearOrder E] [IsStrictOrderedRing E] {g : Mix E}
    {m : Data} {c : ℝ →+* E} (p : g.Fits m c) (i) :
    0<g.dir i ^ 2+g.alt i ^ 2 := by
  apply lt_of_le_of_ne (add_nonneg (_root_.sq_nonneg _) (_root_.sq_nonneg _))
  rw [sq,sq]
  exact (p.dot i i).symm

lemma fixed_point {c : ℝ →+* E} {D : E → E} {a b : E}
    (d : Delta c D) (p : D a=0) (q : D b=0) :
    D (scale a b)=0 ∧ D ∘ point a b=0 := by
  have r : D (a^2+b^2)=0 := by rw [d.law.add,two d.law,two d.law,p,q,mul_zero,mul_zero,zero_add]
  refine ⟨killDiv d.law r (dif_two d.law),components ?_ ?_ d.law.zero⟩
  · change D ((b^2-a^2)/(a^2+b^2))=0
    exact killDiv d.law (by rw [d.law.sub,two d.law,two d.law,p,q,mul_zero,mul_zero,
      sub_zero]) r
  change D (-2*a*b/(a^2+b^2))=0
  apply killDiv d.law _ r
  rw [prodD d.law,prodD d.law,d.law.neg,dif_two d.law,p,q]
  ring

end
end Three.Jacobi

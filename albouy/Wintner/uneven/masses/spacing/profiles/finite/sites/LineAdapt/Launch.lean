module

public import LineAdapt.Orders

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open LineBasis (Axes)
open LineGuard
open Four (Label)

local notation "ps" => PowerSeries ℝ
variable {A : Axes} {a p w : ℝ} {J : Label→Label→ps} {P L N : Label→ps}

lemma from_columns (h : Ledger A.mass A.u A.v A.rate a 0 A.δ A.t p w J P L N) :
    A.Record a p w 0 1 J (triple P L N) where
  table c := by
    cases c
    · exact h.first
    · exact h.second
    exact h.third
  base:=h.start
  inverse i j k:=by rw [Axes.dist,map_one,one_mul];exact h.law i j k
  planar:=h.flat

namespace Site

variable {S : Site} {d g : ℝ}

lemma ready (h : S.Center) (f : S.From a d p g) (u : d≠0) (e : S.raw.P≠0) :
    Ready S.raw p d ((S.plane d (d*S.raw.P) u (mul_ne_zero u e)).data a p (g^2) 0 1) where
  active := e
  nonzero := u
  order5 := fifth h f u
  pitch:=rfl
  slope:=rfl
  rate:=rfl
  start:=Axes.central (A:=S.plane d (d*S.raw.P) u (mul_ne_zero u e)) h
  actual i j _:=S.expanded u e i j

theorem yields (h : S.Center) (f : S.From a d p g) (u : d≠0) (e : S.raw.P≠0) :
    ∃ (v : Data) (x : Positions), Ready S.raw p d v ∧ Law v x ∧ v.a≠0 ∧ v.wide≠0 := by
  obtain ⟨J,P,L,N,l⟩:=Family.data f 1 one_ne_zero
  simp only [one_mul] at l
  let M:=S.plane d (d*S.raw.P) u (mul_ne_zero u e)
  have w:=from_columns (A:=M) l
  exact ⟨_,_,ready h f u e,w.law,Family.scale f,one_ne_zero⟩

theorem sufficient (h : S.Center) (f : S.From a 1 p g) (e : S.raw.P≠0) : FitsAll S.raw := by
  apply LineAdapt.sufficient
  intro d u
  have k : S.From (d*a) d (d*p) (d*g) := by
    unfold From at *
    simpa only [one_mul] using f.adjust u
  obtain ⟨v,x,r⟩:=yields h k u e
  exact ⟨_,v,x,r⟩

end Site

end

end LineAdapt

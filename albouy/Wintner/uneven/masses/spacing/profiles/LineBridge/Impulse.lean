module

public import LineBridge.Square

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

open Beam Finset
variable {i j : Label}
local notation "∆" => (X U V j-X U V i)
local notation "Aᵢ" => rel (X U V) (T U V) i j
local notation "Bᵢ" => rel (X U V) (Z U V) i j

namespace Record
variable (g : Site U V) (r : Record U V a p w s c J P)
include g r

lemma force_term (n : ℕ) (q : Slot) :
    cf n (pc (a * mass U V j)*J i j*(P q j-P q i))=
      a*(Strait.pull (mass U V) (X U V) i j*
        loadTerm (data U V a p w s c) (rows U V P) n q Aᵢ Bᵢ) := by
  by_cases h : i=j
  · simp [h,Strait.pull]
  rw [mul_assoc,PowerSeries.coeff_C_mul,Strait.convolve,Finset.mul_sum,
    loadTerm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [r.read_factor g h,map_sub]
  change _*(_*(LineGuard.rowAt (P q) (n-k) j-LineGuard.rowAt (P q) (n-k) i))=_
  rw [g.relative (LineGuard.rowAt (P q) (n-k))]
  unfold rows Strait.pull
  ring

lemma force_reading (q : Slot) (n : ℕ) (i : Label) :
    cf n (EqualStep.pull (fun j=>a*mass U V j) J (P q) i)=
      a*ordered U V (loadTerm (data U V a p w s c) (rows U V P) n q) i := by
  rw [EqualStep.pull,map_sum,ordered,Strait.mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>r.force_term g n q

lemma vector_step (q : Slot) {n : ℕ} (hn : 0<n) :
    let F:=ordered U V (loadTerm (data U V a p w s c) (rows U V P) n q)
    LineGuard.rowAt (P q) (n+1)=
      (((n:ℝ)*((n:ℝ)+1))⁻¹*a) • ((F-(fun _=>F 0))+
        (LineJet.shift n*atPoint U V Pencil.l) • LineGuard.rowAt (P q) n) := by
  dsimp only
  funext i
  have h:=(r.table q).impulse i n hn
  rw [map_sub,r.force_reading g,r.force_reading g] at h
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [LineGuard.rowAt,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,LineJet.shift]
  rw [mul_assoc,←div_eq_inv_mul,eq_div_iff (by positivity)]
  linear_combination h

lemma step (q i : Slot) {n : ℕ} (hn : 0<n) :
    rows U V P q (n+1) i=((n:ℝ)*((n:ℝ)+1))⁻¹*a *
    (see U V i (loadTerm (data U V a p w s c) (rows U V P) n q)+
      LineJet.shift n*atPoint U V Pencil.l*rows U V P q n i) := by
  have h:=congrArg (view U V i) (r.vector_step g q hn)
  rw [map_smul,map_add,map_sub,map_smul] at h
  have v (d : ℝ) : view U V i (fun _=>d)=0:=congrFun (common d) i
  rw [v,sub_zero] at h
  exact h

end Record

end LineBridge

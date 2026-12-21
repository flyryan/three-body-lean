module

public import LineBasis.Square

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam

namespace Axes
variable {A : Axes}

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {a p w s c : ℝ} {J : Label→Label→ps} {P : Slot→Label→ps}

open Beam Finset
variable {i j : Label}
local notation "∆" => (A.X j-A.X i)
local notation "Aᵢ" => rel (A.X) (A.T) i j
local notation "Bᵢ" => rel (A.X) (A.Z) i j

namespace Record
variable (r : Record A a p w s c J P)
include r

lemma force_term (n : ℕ) (q : Slot) :
    cf n (pc (a * A.mass j)*J i j*(P q j-P q i))=
      a*(Strait.pull (A.mass) (A.X) i j*
        loadTerm (A.data a p w s c) (A.rows P) n q Aᵢ Bᵢ) := by
  by_cases h : i=j
  · simp [h,Strait.pull]
  rw [mul_assoc,PowerSeries.coeff_C_mul,Strait.convolve,Finset.mul_sum,
    loadTerm,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [r.read_factor h,map_sub]
  change _*(_*(LineGuard.rowAt (P q) (n-k) j-LineGuard.rowAt (P q) (n-k) i))=_
  rw [A.relative (LineGuard.rowAt (P q) (n-k))]
  unfold rows Strait.pull
  ring

lemma force_reading (q : Slot) (n : ℕ) (i : Label) :
    cf n (EqualStep.pull (fun j=>a*A.mass j) J (P q) i)=
      a*A.ordered (loadTerm (A.data a p w s c) (A.rows P) n q) i := by
  rw [EqualStep.pull,map_sum,ordered,Strait.mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _=>r.force_term n q

lemma vector_step (q : Slot) {n : ℕ} (hn : 0<n) :
    let F:=A.ordered (loadTerm (A.data a p w s c) (A.rows P) n q)
    LineGuard.rowAt (P q) (n+1)=
      (((n:ℝ)*((n:ℝ)+1))⁻¹*a) • ((F-(fun _=>F 0))+
        (LineJet.shift n*A.rate) • LineGuard.rowAt (P q) n) := by
  dsimp only
  funext i
  have h:=(r.table q).impulse i n hn
  rw [map_sub,r.force_reading,r.force_reading] at h
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [LineGuard.rowAt,Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply,LineJet.shift]
  rw [mul_assoc,←div_eq_inv_mul,eq_div_iff (by positivity)]
  linear_combination h

lemma step (q i : Slot) {n : ℕ} (hn : 0<n) :
    A.rows P q (n+1) i=((n:ℝ)*((n:ℝ)+1))⁻¹*a *
    (A.see i (loadTerm (A.data a p w s c) (A.rows P) n q)+
      LineJet.shift n*A.rate*A.rows P q n i) := by
  have h:=congrArg (A.view i) (r.vector_step q hn)
  rw [map_smul,map_add,map_sub,map_smul] at h
  have v (d : ℝ) : A.view i (fun _=>d)=0:=congrFun (A.common d) i
  rw [v,sub_zero] at h
  exact h

end Record

end Axes

end LineBasis

module

public import ExitTest.Verification
public import ExitTest.Orders

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Beam Set Filter Topology Compass LineCensus
open scoped Matrix Classical
variable {G : ℝ} {m : Four.Label→ℝ} {u b : Row Four.Label ℝ}

namespace Verified

variable {ι : Type} [Fintype ι] {c : Certificate (Name ι)}

/-- A successful finite certificate works for all data of this size. -/
theorem exact (h : Verified c) (o : ι) (m : ι → ℝ) (u b : Row ι ℝ)
    (p : ∀ i,0<m i) : Realized m u b ↔ Feasible (equations c) m u b := by
  obtain ⟨r,k⟩:=h.route
  rw [equations,←k,feasible_data]
  constructor
  · intro x
    have a : Four.Apart u := by
      obtain ⟨T,q,v,s,_⟩:=x
      exact s.away
    exact ⟨a,(realize r o p a).mp x⟩
  rintro ⟨a,w⟩
  exact (realize r o p a).mpr w

theorem flat (h : Verified c) {m : ι → ℝ} {u b : Row ι ℝ}
    {I : Set ℝ} {q v : ℝ → Row ι ℝ} (s : Separate m I q v u)
    (d : Gives m q u b) :
    (∀ᶠ t in atTop, leanOn (q t)) ↔ zeros (equations c) (data m u b) := by
  obtain ⟨r,k⟩:=h.route
  rw [equations,←k,←coefficients_iff]
  exact whole_tail r s d

end Verified

/-- One universal certificate tests all mass lists and all orders. Its
verification uses finitely many identities over the rationals. -/
theorem twelve_orders :
    ∃ c : Certificate (Name Four.Label), Verified c ∧ orders.card=12 ∧
      ∀ (G : ℝ) (m : Four.Label→ℝ), 0<G → (∀ i,0<m i) →
        (∀ u, (∃ b, Feasible (equations c) (fun i=>G*m i) u b) ↔
          Four.Apart u ∧ Realizable G m u) ∧
        (∀ π, π∈successful (equations c) G m ↔ π∈orders ∧
          ∃ u, Four.Apart u ∧ inOrder π u ∧ Realizable G m u) ∧
        (¬Paired m → ∀ A,
         A ∈ (successful (equations c) G m).image (candidate m) ↔ taken G m A) := by
  obtain ⟨c,h⟩:=exists_verified Four.Label
  obtain ⟨r,k⟩:=h.route
  refine ⟨c,h,twelve,?_⟩
  rw [equations,←k]
  exact fun _ _ g p => ⟨fun _ => witness r g p,fun _ => order_iff r g p,
    fun n => subset_iff r g p n⟩

#print axioms exists_verified
#print axioms Verified.exact
#print axioms twelve_orders

end ExitTest

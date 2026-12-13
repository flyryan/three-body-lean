module

public import ThreeBody.SpaceSharedSample

/-! # One prepared physical input, charged by actual coefficient sweeps -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Horizon
namespace Shared
open Steps
variable {M : Masses} {z : ℝ → Phase} {e s u h t b d T L ε : ℝ} {A B I : Sphere}
  {m j k N : ℕ} {l r : ℚ} {back : Bool} {P : Plan} {x y : E} {X V : Triple3}
  {i : Choices} {D : Set ℝ} {f : ℝ → Triple3}

open Arithmetic
variable {p q : Point} {w : Array Point} {c : Circuit.Plan} {d₀ : Enclosures.Input}
  {C : Cache Point} {target tol : ℚ}

open Enclosures
variable {S : Store} {d : Problem} {y₀ : Search.Positions}

def ReadyPages (c : Circuit.Plan) (d₀ : Input) := ∀ p, Ready c (reload d₀ p)

theorem readyPages (c : Circuit.Plan) (hd : Describes d₀ M e (width M e) I) :
    ReadyPages c d₀ :=
  fun p => ready c (reload_ok hd p)

def batch (P : Plan) (c : Circuit.Plan) (d₀ : Input) (h : ReadyPages c d₀) : Feed :=
  fun p => sampleTable c (reload d₀ p) (h p) (terms P) (terms P+3)

lemma batch_runs (P : Plan) (h : ReadyPages c d₀) (p : Point) : 1 ≤ (batch P c d₀ h p).2 := by
  rw [batch,sampleTable_runs]
  exact Nat.succ_le_succ (Nat.zero_le _)

lemma batch_supplies (P : Plan) (hd : Describes d₀ M e (width M e) I) (h : ReadyPages c d₀) :
    Supplies P M e (batch P c d₀ h).rows := by
  intro p
  have hw := sampleTable_ok (reload_ok hd p) (h p) (terms P) (terms P+3)
  refine ⟨by rw [values,Array.size_map]; exact hw.1,?_⟩
  intro k hk
  rw [←real_get]
  exact (hw.2 k hk).trans_eq (by rw [noise,cast_noise,pow_add]; ring)

def Filled (P : Plan) (M : Masses) (e : ℝ) (I : Sphere) (S : Store) : Prop :=
  Reads P S.cache ∧ Accurate P M e I S.cache.real ∧
  S.vectors = uniqueCost P ∧ 2*P.steps + 1 ≤ S.runs

theorem batch_joint (hd : Describes d₀ M e (width M e) A) (h : ReadyPages c d₀)
    (hp : ‖I - p.real‖ ≤ noise P) : Filled P M e I (joint P (batch P c d₀ h) p) := by
  have hs := batch_supplies P hd h
  unfold Filled
  rw [joint_cache]
  exact ⟨program_reads _ _ _ _,hs.accurate hp,joint_counts hs (batch_runs P h) p⟩

def buildStore (P : Plan) (c : Circuit.Plan) (d : Problem) : Option Store :=
  if h : d.Valid then
    let req := cartesian d h
    let hd := cartesian_ok h
    let p := aligned P req (fun i => (hd.seed i).readable)
    some (joint P (batch P c req (readyPages c hd)) p)
  else none

theorem built (h : d.Valid) (P : Plan) (c : Circuit.Plan) :
    ∃ S, buildStore P c d = some S ∧
      let M := (d.system h).physical
      let X := Search.realize d.X
      Filled P M (M.energyOf X (Search.realize d.V)) (starting M X (Search.realize d.V) (chart d h)) S := by
  rw [buildStore,dite_eq_left h]
  exact ⟨_,rfl,batch_joint (cartesian_ok h) _ (aligned_ok P (cartesian_ok h) _)⟩

def readStore (P : Plan) (S : Store) (d : Problem) (target tol : ℚ) :=
  ((fastQuery P S.cache target).1.find? (tryTicket target tol)).map
    (fun ticket => absolute d target ticket.2.1)

theorem readStore_ok (hc : buildStore P c d = some S)
    (ho : readStore P S d target tol = some y₀) :
    ∃ h : d.Valid, ∀ D f, d.Flight h D f →
      (target:ℝ) ∈ D ∧ ‖f target - Search.realize y₀‖ < (tol:ℝ) := by
  have h : d.Valid := by
    by_contra hn
    rw [buildStore,dite_eq_right hn] at hc
    contradiction
  obtain ⟨S',hc',hr,ha,-⟩ := built h P c
  rw [hc,Option.some.injEq] at hc'
  subst S'
  rw [readStore,fastQuery_eq hr] at ho
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ho
  refine ⟨h,fun D f H => ?_⟩
  rw [absolute_ok h]
  exact lookup_sound H (chart_covers h) ha hw

def Store.scalarOps (S : Store) (P : Plan) (c : Circuit.Plan) :=
  S.runs * Circuit.totalOps c (terms P - 1)

theorem Store.scalarOps_eq (S : Store) (P : Plan) (hc : Circuit.ordinaryCost c = true) :
    let n := terms P - 1
    S.scalarOps P c = S.runs * (496*(n*(n+1))+417*n) := by
  simp only [Store.scalarOps,Circuit.ordinary_ops hc]

end Shared
end Horizon

end ThreeBody.Space

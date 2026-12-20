module

public import Survey.Radial

@[expose] public section
namespace Survey
open Compass Set Filter Topology Tilt Four Horizon
open scoped Matrix
variable {α : Type} {m : Label → ℝ} {u : Row Label ℝ} {G : ℝ}
  {i j k l : Label} {A : Input} {D : Table ℝ}

def residual (x : Input) (B : Ops α) (T : Table α) (c : α) (i j : Label) :=
  B.sub (B.scale (x.data 1 0) (change x B T i j)) (B.scale (dot x i j) c)

def common (x : Input) : Consumer := fun B T =>
  let c:=change x B T 1 1
  decide (∀ i j,B.isZero (residual x B T c i j)=true)

/-- A fixed nonzero first edge is required. All six square roots are handled
by exact rational sign arithmetic, including dependencies among the roots. -/
def central (x : Input) : Bool := inspect x (common x)

variable {B : Ops α} {f : α → ℝ} {T : Table α}

lemma residual_ok (w : edge u=A.squares) (h : Models B f)
    (a : ∀ i j,f (T i j)=len (u i-u j)) (i j : Label) :
    B.isZero (residual A B T (change A B T 1 1) i j)=true ↔
    relative A.masses u i j*edge u 1 0 = relative A.masses u 1 1*inner u i j := by
  have e : (A.data 1 0:ℝ)=edge u 1 0 := by rw [w];rfl
  rw [h.isZero,residual,h.sub,h.scale,h.scale,dot_real w,change_ok w h a,
    change_ok w h a,e,sub_eq_zero,mul_comm,mul_comm (inner u i j)]

theorem central_iff (w : edge u=A.squares) : central A=true ↔ Proportional A.masses u := by
  apply inspect_ok w
  intro β C g S h b
  simp only [common,decide_eq_true_eq,Proportional,residual_ok w h b]

theorem distinct_iff (g : 0<G) (w : edge u=A.squares) (d : Four.Apart u) :
    central A=false ↔ Beam.Independent (fun i=>G*A.masses i) u := by
  rw [projected g d,←central_iff w]
  rw [Bool.not_eq_true]

end Survey

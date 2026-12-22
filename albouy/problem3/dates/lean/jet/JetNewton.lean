import JetTable

/-! Identify the circuit on the positive distance lift with the actual
Newtonian derivation of the ordinary package. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data

def data : Data := ⟨1,2,3,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def lift : Row Phase :=
  ![edgeP .x 0,edgeP .x 1,edgeP .x 2,edgeP .y 0,edgeP .y 1,edgeP .y 2,
    edgeV .x 0,edgeV .x 1,edgeV .x 2,edgeV .y 0,edgeV .y 1,edgeV .y 2,
    60 * invVar .x,60 * invVar .y,60 * invVar .z]

def fast (p : Phase) := 216000 * data.derivative p
lemma law : Law fast := by
  constructor
  · intro a b; rw [fast,data.law.add,mul_add]; rfl
  · intro a b
    change fast (a*b) = fast a*b+a*fast b
    unfold fast
    rw [prodD data.law]; ring

lemma sum_edge : edgeP .z = edgeP .x + edgeP .y := by
  rw [← position_edge,← position_edge,← position_edge]; rfl

private lemma piece (u : Edge → ℝ) (e : Edge) (i : Fin 3) :
    data.forcePart u e i =
      sc (u e * data.coupling e) * invVar e ^ 3 * edgeP e i := by
  simp only [forcePart,Pi.smul_apply,smul_eq_mul,weight,map_mul,map_pow,invVar]
  rw [← mul_assoc]
  rfl

private lemma first (i : Fin 3) :
    fast (edgeV .x i) = Expr.read lift (left i) := by
  have h := congrFun data.force_left i
  simp only [Function.comp_apply,total,Pi.neg_apply,Pi.add_apply,piece,data.cl_coupling] at h
  rw [fast,h,sum_edge]
  fin_cases i <;>
    norm_num [map_ofNat,data,leftMass,left,cube,A,B,C,X,Y,Z,lift,Expr.read,
      show ∀ a b, Expr.read lift (a*b) = Expr.read lift a * Expr.read lift b from
        fun _ _ => rfl] <;> ring

private lemma second (i : Fin 3) :
    fast (edgeV .y i) = Expr.read lift (right i) := by
  have h := congrFun data.force_right i
  simp only [Function.comp_apply,total,Pi.neg_apply,Pi.add_apply,piece,data.cr_coupling] at h
  rw [fast,h,sum_edge]
  fin_cases i <;>
    norm_num [map_ofNat,data,rightMass,right,cube,A,B,C,X,Y,Z,lift,Expr.read,
      show ∀ a b, Expr.read lift (a*b) = Expr.read lift a * Expr.read lift b from
        fun _ _ => rfl] <;> ring

private lemma reciprocal (e : Edge) :
    fast (60 * invVar e) =
      -60 * (60 * invVar e)^3 * (edgeP e ⋆₃ edgeV e) := by
  have z : data.derivative 60 = 0 := by simpa only [map_ofNat] using data.dsc 60
  rw [fast,prodD data.law,z,invVar,data.Dinv,Data.radial]
  ring

lemma equations (i : Slot) : fast (lift i) = Expr.read lift (flow i) := by
  have p (e : Edge) (i : Fin 3) : fast (edgeP e i) = 216000 * edgeV e i :=
    congrArg (216000 * ·) (congrFun (data.dpos e) i)
  fin_cases i
  · exact p .x 0
  · exact p .x 1
  · exact p .x 2
  · exact p .y 0
  · exact p .y 1
  · exact p .y 2
  · exact first 0
  · exact first 1
  · exact first 2
  · exact second 0
  · exact second 1
  · exact second 2
  all_goals
    norm_num [flow,radial,cube,A,B,C,X,Y,Z,U,W,T,dot,lift,Expr.read,
      reciprocal,sum_edge,dot3,show edgeV .z = edgeV .x + edgeV .y from rfl,
      show ∀ a b, Expr.read lift (a*b) = Expr.read lift a * Expr.read lift b from fun _ _ => rfl,
      show ∀ a b, Expr.read lift (a+b) = Expr.read lift a + Expr.read lift b from fun _ _ => rfl]
    ring

def sensor := Expr.read lift reading
def meter (n : ℕ) := data.derivative^[n] sensor

lemma time_row (n : ℕ) : Expr.read lift (jet n) = 216000^n * meter n := by
  rw [jet,Expr.series_read law lift _ _ (Expr.stages_read law flow lift equations n)]
  change fast^[n] sensor = _
  induction n with
  | zero => simp [meter]
  | succ n ih =>
    have z : data.derivative (216000^n) = 0 := by
      simpa only [map_pow,map_ofNat] using data.dsc (216000^n)
    rw [Function.iterate_succ_apply',ih,fast,prodD data.law,z]
    unfold meter
    rw [Function.iterate_succ_apply',pow_succ]
    ring

lemma sensor_read {p w : Triple} (a : data.Valid (p,w)) :
    observe (relative (p,w)) sensor = 6 * p.a 2 := by
  have r := p.admissible.mpr a.1
  have h := congrArg (fun t : Triple => t.a 2) (data.centered_body (p:=p) a.2.1)
  change sample p.pair w.pair _ = _
  rw [sample_eq r]
  have q (e : Edge) (i : Fin 3) : atState r w.pair (edgeP e i) = edgeAt p.pair e i :=
    congrFun (at_q r w.pair e) i
  change atState r w.pair (((-5:ℤ):Phase) * edgeP .x 2 + ((-3:ℤ):Phase) * edgeP .y 2) = _
  rw [map_add,map_mul,map_mul,q,q,map_intCast,map_intCast,← h]
  norm_num [data,body,mass]
  ring

end
end Three.OneJet

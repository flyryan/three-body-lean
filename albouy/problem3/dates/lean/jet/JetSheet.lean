import JetNewton

/-! Recover the positive physical sheet from the three polynomial
constraints. The first seven outputs fix the sheet, energy and spin. -/
namespace Three.OneJet
noncomputable section
open RealPhase RealPhase.Data

def gaps (x : Row ℝ) : Point := pack ![x 0,x 1,x 2] ![x 3,x 4,x 5]
def rates (x : Row ℝ) : Point := pack ![x 6,x 7,x 8] ![x 9,x 10,x 11]
def snap (x : Row ℝ) : Snapshot := (data.body (gaps x),data.body (rates x))
def positive (x : Row ℝ) := 0 < x 12 ∧ 0 < x 13 ∧ 0 < x 14

structure Sheet (x : Row ℝ) : Prop where
  valid : data.Valid (snap x)
  first : x 12 = 60 * (RealPhase.dist (gaps x) .x)⁻¹
  second : x 13 = 60 * (RealPhase.dist (gaps x) .y)⁻¹
  third : x 14 = 60 * (RealPhase.dist (gaps x) .z)⁻¹

private lemma radius {u : ℝ} {q : Point} {e : Edge} (h : 0 < u)
    (k : u*u*(edgeAt q e ⋆₃ edgeAt q e) = 3600) :
    RealPhase.dist q e ≠ 0 ∧ u = 60 * (RealPhase.dist q e)⁻¹ := by
  have p : u * RealPhase.dist q e = 60 := by
    have r := congrArg Real.sqrt k
    rw [Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self h.le,
      show (3600:ℝ) = 60*60 by norm_num,Real.sqrt_mul_self (by norm_num)] at r
    exact r
  have ne : RealPhase.dist q e ≠ 0 := by intro b; rw [b,mul_zero] at p; norm_num at p
  exact ⟨ne,by rw [← p,mul_inv_cancel_right₀ ne]⟩

lemma sheet {x : Row ℝ} (p : positive x)
    (a : run outputs x 0 = 3600) (b : run outputs x 1 = 3600) (c : run outputs x 2 = 3600) :
    Sheet x := by
  have r := radius (q:=gaps x) (e:=.x) p.1 (by
    simp only [dot3,at_x]; exact a)
  have s := radius (q:=gaps x) (e:=.y) p.2.1 (by
    simp only [dot3,at_y]; exact b)
  have t := radius (q:=gaps x) (e:=.z) p.2.2 (by
    simp only [at_z,dot3,Pi.add_apply,at_x,at_y]; exact c)
  refine ⟨⟨?_,data.body_centered _,data.body_centered _⟩,r.2,s.2,t.2⟩
  change (data.body (gaps x)).apart
  rw [← Triple.admissible,data.body_pair]
  intro e
  cases e
  · exact r.1
  · exact s.1
  · exact t.1

variable {x : Row ℝ}

lemma Sheet.coords (s : Sheet x) : observe (relative (snap x)) ∘ lift = x := by
  have a : Apart (gaps x) := by
    have v := (snap x).1.admissible.mpr s.valid.1
    simpa only [snap,data.body_pair] using v
  simp only [snap,relative,data.body_pair,observe,sample_eq a]
  have p (e : Edge) (i : Fin 3) : atState a (rates x) (edgeP e i) = edgeAt (gaps x) e i :=
    congrFun (at_q a _ e) i
  have v (e : Edge) (i : Fin 3) : atState a (rates x) (edgeV e i) = edgeAt (rates x) e i :=
    congrFun (at_v a _ e) i
  funext i
  fin_cases i <;> simp [lift,p,v,invVar,at_C,value_inv,map_ofNat,← s.first,← s.second,
    ← s.third,at_x,at_y] <;> rfl

lemma Sheet.energy (s : Sheet x) :
    run outputs x 3 = 360 * data.energy (snap x).1 (snap x).2 := by
  have k : ∀ e, RealPhase.dist (snap x).1.pair e = RealPhase.dist (gaps x) e :=
    fun e => by rw [snap,data.body_pair]
  change Expr.read x OneJet.energy = _
  rw [Data.energy,potential,← Triple.dist_x,← Triple.dist_y,← Triple.dist_z,k,k,k]
  norm_num [OneJet.energy,dot,A,B,C,U,W,T,Expr.read,s.first,s.second,s.third,
    show ∀ a b, Expr.read x (a*b) = Expr.read x a * Expr.read x b from fun _ _ => rfl,
    show ∀ a b, Expr.read x (a+b) = Expr.read x a + Expr.read x b from fun _ _ => rfl,
    kinetic,data,snap,body,mass,dot3,rates,pack,at_x,at_y,div_eq_mul_inv]
  ring

lemma spin_read (x : Row ℝ) :
    ![run outputs x 4,run outputs x 5,run outputs x 6] =
      (6:ℝ) • data.angular (snap x).1 (snap x).2 := by
  change ![Expr.read x (spin 1 2),Expr.read x (spin 2 0),Expr.read x (spin 0 1)] = _
  funext i
  fin_cases i <;>
    norm_num [spin,torque,X,Y,Z,U,W,T,Expr.read,
      show ∀ a b, Expr.read x (a*b) = Expr.read x a * Expr.read x b from fun _ _ => rfl,
      show ∀ a b, Expr.read x (a+b) = Expr.read x a + Expr.read x b from fun _ _ => rfl,
      angular,data,snap,body,mass,cross,gaps,rates,pack,at_x,at_y] <;> ring

abbrev Values := Fin 8 → ℝ
def scalar (i : Fin 8) : Phase := sc (1/6) * meter i.val
def rows (r : Snapshot) : Values := fun i => observe (relative r) (scalar i)

lemma Sheet.readings (s : Sheet x) (n : Fin 8) :
    Expr.read x (jet n.val) = 216000^n.val * 6 * rows (snap x) n := by
  have h := Expr.map (observe (relative (snap x))) lift (jet n.val)
  rw [s.coords,time_row,map_mul,map_pow,map_ofNat] at h
  rw [← h,rows,scalar,map_mul,read_scalar s.valid]
  ring

end
end Three.OneJet

module

public import LineFold.Exclude

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


/-- A unit upper triangular change of label columns. -/
structure Switch where
  p : ℝ
  a : ℝ
  v : ℝ

abbrev Test := ℝ→ℝ→ℝ

namespace Switch
variable (b : Switch)

def first (x : ℝ) := b.p+x
def second (x y : ℝ) := b.a+b.v*x+y

def action (r : Row ℝ) : Row ℝ :=
  let y:=r .second-b.v*r .third
  triple (r .first-b.p*y-b.a*r .third) y (r .third)

def matrix : Row ℝ →ₗ[ℝ] Row ℝ where
  toFun := b.action
  map_add' x y := by
    funext i
    cases i <;> simp only [action,Pi.add_apply,triple] <;> ring
  map_smul' c x := by
    funext i
    cases i <;> simp only [action,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,triple] <;> ring

def pull : Test →ₗ[ℝ] Test where
  toFun f x y:=f (b.first x) (b.second x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def act (x : Positions) : Positions := fun i j=>b.matrix (x i j)

def see (s : Data) (i : Slot) : Observe where
  toFun f := b.matrix (fun j=>s.obs j (b.pull f)) i
  map_add' f g := by
    let v : Test→Row ℝ:=fun f j=>s.obs j (b.pull f)
    have e : v (f+g)=v f+v g:=by funext j;simp only [v,map_add,Pi.add_apply]
    exact congrFun (congrArg b.matrix e |>.trans (map_add _ _ _)) i
  map_smul' c f := by
    let v : Test→Row ℝ:=fun f j=>s.obs j (b.pull f)
    have e : v (c • f)=c • v f:=by funext j;simp only [v,map_smul,Pi.smul_apply]
    exact congrFun (congrArg b.matrix e |>.trans (map_smul _ _ _)) i

def onData (s : Data) : Data :=
  ⟨s.a,0,0,s.wide,s.high,s.rate,b.see s⟩

lemma value (z : Row ℝ) (x y : ℝ) :
    lin (b.matrix z) (b.first x) (b.second x y)=lin z x y := by
  change lin (b.action z) _ _=_
  simp only [lin,action,triple,first,second]
  ring

lemma det (x y z : Row ℝ) :
    volume (b.matrix x) (b.matrix y) (b.matrix z)=volume x y z := by
  change volume (b.action x) (b.action y) (b.action z)=_
  simp only [volume,action,triple]
  ring

end Switch

end

end LineAdapt

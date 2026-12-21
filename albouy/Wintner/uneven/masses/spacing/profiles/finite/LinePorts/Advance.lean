module

public import LinePorts.Force

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


namespace Frame
variable (F : Frame)
variable {m U V : Col} {J : Label→Label→PS} {P : Jet}

lemma step (a : EqualStep.Table m 0 (1/2) J U V P)
    (v : Cov) (h : Flat v) :
    Advance (observe v P) (scan (F.weights m v) (F.loads m J P)) := by
  intro n l
  let z := EqualStep.pull m J P
  have g : (2*(n:ℝ)*(n+1)) • rowAt P (n+1) =
      (2-(n:ℝ)*(n-1)) • rowAt P n + (2:ℝ) • (fun i=>cf n (z i-z 0)) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,rowAt,z]
    linear_combination 2*a.impulse i n l
  have u:=congrArg v g
  rw [map_add,map_smul,map_smul,map_smul,read_sub _ _ h] at u
  rw [F.force,cf_read,cf_read]
  rw [show (fun i=>cf n (EqualStep.pull m J P i))=rowAt z n from rfl]
  simpa only [smul_eq_mul,cf_read] using u

lemma drive (a : EqualStep.Table m 0 (1/2) J U V P) :
    Drive (F.table m) (F.resolve P) (F.loads m J P) :=
  ⟨F.step a _ F.x0,F.step a _ F.y0,F.step a _ F.z0⟩

lemma seed (a : EqualStep.Table m 0 (1/2) J U V P) (v : Cov) :
    Seed (observe v P) (v U) (v V) := by
  rw [Seed,cf_read,cf_read,show rowAt P 0=U from funext a.start,
    show rowAt P 1=V from funext a.offset]
  exact ⟨rfl,rfl⟩

end Frame

end

end LinePorts

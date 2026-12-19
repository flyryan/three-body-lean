module

public import Reef.Twin

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

variable {R : Graph} {b : ℂ} {f g z : ps} {a : TT}

theorem ground (b : ℂ) :
    ∃ R : Graph, Tape b R ∧ R ≤ Plain ∧ ∀ f : ps, Stack f → Dom R f := by
  obtain ⟨R,r,u,e,m⟩ := (Sat.tape (Origin.tape b)).max Plain (Sat.plain _)
  have atom (f : ps) (h : Atom f) (k : IsUnit f) : Dom R f := by
    by_contra o
    obtain ⟨w,g,n,j,v⟩ := radical b h k.ne_zero
    obtain ⟨l,d,s⟩ := derivative_over h k
    obtain ⟨y,a⟩ := (rational b d).mono r
    have p := Twin.tape u (r _ _ j) a s o (along_root u (r _ _ j) a s n v)
    have i : Twin R f w ≤ Plain := by
      rintro _ _ ⟨_,_,_,_,c,t,rfl,rfl⟩
      exact ⟨(e _ _ c).1.add ((e _ _ t).1.mul h.pack),
        (e _ _ c).2.add ((e _ _ t).2.mul g)⟩
    exact o ⟨_,m _ p i (Twin.le u _ _) _ _ (Twin.root u _ _)⟩
  refine ⟨R,u,e,?_⟩
  intro f h
  induction h with
  | nil => exact u.nil
  | @cons x y h _ j =>
    apply u.plus _ j
    by_cases p : x=0
    · rw [p]; exact u.nil
    obtain ⟨n,g,l,k,rfl⟩ := normalized h p
    exact u.times ⟨_,u.pow u.ind n⟩ (atom g l k)

structure Shore (b : ℂ) (R : Graph) : Prop extends Tape b R where
  steady : ∀ {f g}, R f g → Static g
  body : ∀ {f}, Stack f → Dom R f
  vanish : ∀ {z f c}, Atom z → z≠0 → Pulse z f c → Dom R f → c=0
  pulse : ∀ {z f c}, Atom z → z≠0 → Pulse z f c → Dom R (δ f)

theorem shore (b : ℂ) : ∃ R, Shore b R := by
  obtain ⟨R,u,d,k⟩ := ground b
  refine ⟨Sat R,Sat.tape u,fun h => Sat.static (fun _ _ l => (d _ _ l).2) h,
    fun h => (k _ h).mono (Sat.le u),?_,?_⟩
  · rintro z f c i n v ⟨_,p,y,q,j,l,t,_⟩
    have g : p≠0 := by
      rintro rfl
      exact ((l 0).and (u.sound j 0)).exists.elim fun _ h => h.1 h.2
    have a := (Echo.hit v).sub
      (Echo.clear (d _ _ t).1 (d _ _ j).1 g)
    rw [sub_self,sub_zero] at a
    exact PowerSeries.C_injective ((a.zero i n).trans (map_zero pc).symm)
  · intro z f c i n v
    obtain ⟨k',h⟩ := k _ (v.measured i n)
    unfold tick at h
    rw [←mul_assoc] at h
    refine ⟨k'/(point b * point b),_,_,_,u.mul u.ind u.ind,
      (point_nonzero b).mul (point_nonzero b),h,?_⟩
    intro r
    filter_upwards [point_nonzero b r] with t l
    exact mul_div_cancel₀ _ (mul_ne_zero l l)

end Reef

module

public import EqualStep.LeadSeq
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Reject
set_option maxHeartbeats 280000
open Polynomial

def checkMod (bits p : ℕ) (f g u v c : Seq) : Bool :=
  let s:Site:=⟨2^bits,[]⟩
  let x:=unit s 1
  vanishes s (sub
    (total (times s (lin s x u) (lin s x f)) (times s (lin s x v) (lin s x g)))
    (total (constant s 1) (scale s p (lin s x c))))

variable {bits p : ℕ} {f g u v c : Seq}

lemma proofInt (h : checkMod bits p f g u v c=true) :
    lift ℤ u * lift ℤ f + lift ℤ v * lift ℤ g = 1 + C (p : ℤ) * lift ℤ c := by
  apply Polynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  apply Polynomial.funext
  intro t
  let s:Site:=⟨2^bits,[]⟩
  have a : Sound s [t] (unit s 1) t := by
    apply (generator _ _ _).congr
    simp [s,tag]
  have e:=(((a.lin u).multiply (a.lin f)).add ((a.lin v).multiply (a.lin g))).eq
    ((Sound.unit s [t]).add ((a.lin c).scaleBy p)) h
  simp only [Polynomial.map_add,Polynomial.map_mul,map_lift,Polynomial.map_one,map_C,
    eval_add,eval_mul,real_eval,eval_one,eval_C]
  simpa using e

lemma coprime (h : checkMod bits p f g u v c=true) :
    IsCoprime (lift (ZMod p) f) (lift (ZMod p) g) := by
  refine ⟨lift _ u,lift _ v,?_⟩
  have w := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (proofInt h)
  simp only [Polynomial.map_add,Polynomial.map_mul,map_lift,Polynomial.map_one,map_C] at w
  simpa using w

lemma survives [Fact p.Prime] (f : Seq) (h : lead f % p ≠ 0) :
    lift ℝ f≠0 ∧ (lift ℝ f).natDegree=(lift ℤ f).natDegree ∧
    (lift (ZMod p) f).natDegree=(lift ℤ f).natDegree := by
  have k : (lead f : ZMod p)≠0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun e => h (Int.emod_eq_zero_of_dvd e)
  have a : lead f ≠ 0 := fun e => k (by rw [e,Int.cast_zero])
  have s := degree (R:=ℤ) f (by simpa using a)
  have t := degree (R:=ℝ) f (by exact_mod_cast a)
  have b := degree f k
  exact ⟨t.1,Nat.succ.inj (t.2.trans s.2.symm),Nat.succ.inj (b.2.trans s.2.symm)⟩

lemma moved (R : Type) [CommRing R] (f g : Seq)
    (ef : (lift R f).natDegree = (lift ℤ f).natDegree)
    (eg : (lift R g).natDegree = (lift ℤ g).natDegree) :
    resultant (lift R f) (lift R g)= (Int.castRingHom R) (resultant (lift ℤ f) (lift ℤ g)) := by
  have h := resultant_map_map (lift ℤ f) (lift ℤ g) (lift ℤ f).natDegree
    (lift ℤ g).natDegree (Int.castRingHom R)
  rw [map_lift,map_lift] at h
  rw [ef,eg]
  exact h

lemma root {t : ℝ} (a : monoEval t f=0) (b : monoEval t g=0) (e : lift ℝ f ≠ 0) :
    resultant (lift ℝ f) (lift ℝ g)=0 := by
  refine resultant_eq_zero_iff.mpr ⟨Or.inl e,?_⟩
  rintro ⟨u,v,hv⟩
  have eq := congrArg (Polynomial.eval t) hv
  rw [eval_add,eval_mul,eval_mul,real_eval,real_eval,a,b,mul_zero,mul_zero,add_zero,eval_one] at eq
  exact zero_ne_one eq

lemma down {t : ℝ} (a : monoEval t f=0) (b : monoEval t g=0) (e : lift ℝ f ≠ 0)
    (ef : (lift ℝ f).natDegree = (lift ℤ f).natDegree)
    (eg : (lift ℝ g).natDegree = (lift ℤ g).natDegree) :
    resultant (lift ℤ f) (lift ℤ g)=0 := by
  have hh:= (moved ℝ f g ef eg).symm.trans (root a b e)
  exact Int.cast_eq_zero.mp hh

lemma safe (R : Type) [Field R] {f g : Seq}
    (ef : (lift R f).natDegree = (lift ℤ f).natDegree)
    (eg : (lift R g).natDegree = (lift ℤ g).natDegree)
    (h : IsCoprime (lift R f) (lift R g)) :
    resultant (lift ℤ f) (lift ℤ g)≠0 := by
  intro hi
  have hm : resultant (lift R f) (lift R g)=0 := (moved R f g ef eg).trans (by rw [hi,map_zero])
  exact (resultant_eq_zero_iff.mp hm).2 h

/-- A modular Bézout identity at full degree excludes every real common zero. -/
lemma incompatible [Fact p.Prime] (h : checkMod bits p f g u v c=true)
    (x : lead f % p≠0) (y : lead g % p≠0)
    {t : ℝ} (a : monoEval t f=0) (b : monoEval t g=0) : False := by
  obtain ⟨e,ef,ff⟩:=survives f x
  obtain ⟨_,eg,fg⟩:=survives g y
  exact safe (ZMod p) ff fg (coprime h) (down a b e ef eg)

end Reject

end EqualStep.Pack

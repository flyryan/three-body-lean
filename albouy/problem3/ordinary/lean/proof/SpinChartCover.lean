import SpinChartAtFinite

/-! The derivative on unit square roots over a local coefficient ring. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


abbrev cover (R : Subring K) (ρ : Fin 3 → K) := Branch.join R ρ Finset.univ

lemma cover_root (R : Subring K) (ρ : Fin 3 → K) (i : Fin 3) : ρ i∈cover R ρ :=
  Branch.member R ρ (Finset.mem_univ i)

lemma inverse_square (m : u∈T) (n : u≠0) (v : (u*u)⁻¹∈T) : u⁻¹∈T := by
  have k := T.mul_mem m v
  rwa [mul_inv,←mul_assoc,mul_inv_cancel₀ n,one_mul] at k

structure UnitsAt (R : Subring K) (ρ : Fin 3 → K) : Prop where
  sq : ∀ i, ρ i*ρ i∈R
  ne : ∀ i, ρ i≠0
  inv : ∀ i, (ρ i*ρ i)⁻¹∈R

lemma UnitsAt.inv_root (r : UnitsAt R ρ) (i : Fin 3) : (ρ i)⁻¹∈cover R ρ :=
  inverse_square (cover_root R ρ i) (r.ne i) (Branch.base _ _ (r.inv i))

lemma UnitsAt.rates [CharZero F] (r : UnitsAt R ρ)
    (l : Law δ) (a : Branch.Parameter (cover R ρ) q)
    (m : c₀∈cover R ρ)
    (k : R≤tested (RingHom.id K) G (cover R ρ) c₀ l) :
    ∀ x∈cover R ρ, δ (pos G x)∈target G (cover R ρ) := by
  have v : cover R ρ≤tested (RingHom.id K) G (cover R ρ) c₀ l :=
    Branch.join_le k (fun i _ => unit_test l a.half (r.ne i)
      (cover_root R ρ i) (r.inv_root i) (k (r.sq i)))
  exact fun _ b => lower l m (v b)

end
end Three.Charted

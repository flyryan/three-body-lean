import SpinChartDistant

/-! Preservation of a simple branch after two successive square roots. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable {R T : Subring K} {v₀ : Fin 4 → K}
variable {G : UV K →+* F} {q c₀ : K} {ρ : Fin 3 → K}


theorem distant [CharZero F] (h : Lift (RingHom.id K) 1 1 G D δ)
    (f : Newton P B w D) (r : Weights P B (RingHom.id K) (cover R ρ) q 1 1 1 c₀)
    (a : Branch.Parameter (cover R ρ) q) (u : UnitsAt R ρ)
    (j : q*P.x=1) (k : Source B (reciprocal P q) R) :
    Control (cover R ρ) q G δ :=
  unscaled h f r a u (k.test h f (fun _ m => Branch.base _ _ m) r.constants
    (distant_gen h f r j)) (distant_parameter h f r j)

lemma root_rate [CharZero F] (l : Law δ) (q₀ : q≠0) (e : t*t=ι q)
    (p : Branch.Parameter S t) (k : q*q∈tested ι g S (t^4) l) :
    q∈tested ι g S (ι q) l := by
  have v : ι q∈S := e ▸ S.mul_mem p.mem p.mem
  have y : pos g (t^4)=pos g (ι q)*point ι g q := by
    change pos g (t^4)=pos g (ι q)*pos g (ι q)
    rw [←map_mul,←e]
    congr 1
    ring
  apply Locus.order_square (φ:=point ι g) l q₀ (old g v) (inv_two g p.half)
  rw [←y]
  exact k

lemma next_rate [CharZero F] (l : Law δ) (e : t*t=ι q)
    (p : Branch.Parameter S t) (k : q∈tested ι g S (ι q) l) :
    Multiple (target g S) (pos g t) (δ (pos g t)) := by
  have z : t*t∈Locus.order (pos g) (target g S) (pos g t*pos g t) l := by
    rw [←map_mul,e]
    exact ⟨old g (e ▸ S.mul_mem p.mem p.mem),k.2⟩
  exact (Locus.order_square l p.ne (old _ p.mem) (inv_two _ p.half) z).2

structure AtRoot (R : Subring K) (ρ : Fin 3 → K) (i : Fin 3) : Prop where
  sq : ∀ j, ρ j*ρ j∈R
  ne : ∀ j, ρ j≠0
  inv : ∀ j, j≠i → (ρ j*ρ j)⁻¹∈R

lemma AtRoot.inv_root {i : Fin 3} (r : AtRoot R ρ i) (j : Fin 3) (l : j≠i) :
    (ρ j)⁻¹∈cover R ρ :=
  inverse_square (cover_root R ρ j) (r.ne j) (Branch.base _ _ (r.inv j l))

end
end Three.Charted

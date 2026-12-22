import SampleTermShared

/-! The clock, scale, coordinates and polynomial combinations can be measured. -/
namespace Three.SampleTerm
noncomputable section
open MvPolynomial Filter Topology Set SampleSwap SampleLimit
variable {ι κ ν : Type}


variable {f g : Signal ι}

lemma plain (p : Equation ι)
    (e : ∀ s t x, val s t x p = f s t x) : Term f := by
  refine ⟨Empty,inferInstance,0,rename Sum.inl p,⟨?_,?_⟩⟩
  · exact fun _ _ _ => ⟨0,map_zero _⟩
  intro s t x w _
  rw [val,eval₂Hom_rename]
  exact e s t x

namespace Term

theorem const (r : ℝ) : Term (ι:=ι) (fun _ _ _ => r) :=
  plain (C (Polynomial.C (Polynomial.C r))) (fun _ _ _ => constant ..)

theorem clock : Term (ι:=ι) (fun s _ _ => s) := by
  apply plain (C (Polynomial.C Polynomial.X))
  intro s t x
  rw [val,eval₂Hom_C,read_C,atClock,read_X]

theorem scale : Term (ι:=ι) (fun _ t _ => t) := by
  apply plain (C Polynomial.X)
  intro s t x
  rw [val,eval₂Hom_C,read_X]

theorem var (j : ι) : Term (fun _ _ x => x j) := plain (X j) fun _ _ _ => coord ..

theorem add (a : Term f) (b : Term g) : Term (fun s t x => f s t x + g s t x) := by
  obtain ⟨J,h,p,z,u,k,l⟩ := pair a b
  refine ⟨J,h,p,z+u,⟨k.feasible,?_⟩⟩
  intro s t x w e
  rw [map_add,k.sound e,l.sound e]

theorem mul (a : Term f) (b : Term g) : Term (fun s t x => f s t x * g s t x) := by
  obtain ⟨J,h,p,z,u,k,l⟩ := pair a b
  refine ⟨J,h,p,z*u,⟨k.feasible,?_⟩⟩
  intro s t x w e
  rw [map_mul,k.sound e,l.sound e]

theorem neg (a : Term f) : Term (fun s t x => - f s t x) := by
  simpa only [neg_one_mul] using (const (-1)).mul a

theorem sub (a : Term f) (b : Term g) : Term (fun s t x => f s t x - g s t x) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem pow (a : Term f) (n : ℕ) : Term (fun s t x => f s t x ^ n) := by
  obtain ⟨J,h,p,z,k⟩ := a
  refine ⟨J,h,p,z^n,⟨k.feasible,?_⟩⟩
  intro s t x w e
  rw [map_pow,k.sound e]

end Term

end
end Three.SampleTerm

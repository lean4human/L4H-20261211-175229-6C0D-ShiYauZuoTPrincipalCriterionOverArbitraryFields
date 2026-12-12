import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (F : Type) [Field F] (A : Type) [CommRing A] [Algebra F A]
    [IsLocalRing A] [IsNoetherianRing A],
    Nonempty (IsLocalRing.ResidueField A ≃ₐ[F] F) →
      ∀ (n : ℕ) (components : Fin n → A →ₗ[F] A),
        let valueIdeal (f : A) : Ideal A :=
          Ideal.span (Set.range fun j => components j f)
        ∀ (mul_le : ∀ a f : A, valueIdeal (a * f) ≤ valueIdeal f) (I : Ideal A),
          let imageIdeal (J : Ideal A) : Ideal A :=
            ⨆ f : J, valueIdeal f
          let delta : Ideal A := {
            carrier := {f | valueIdeal f ≤ I}
            zero_mem' := Ideal.span_le.mpr (by
              rintro _ ⟨j, rfl⟩
              change components j 0 ∈ I
              rw [map_zero]
              exact I.zero_mem)
            add_mem' := by
              intro f g hf hg
              apply Ideal.span_le.mpr
              rintro _ ⟨j, rfl⟩
              change components j (f + g) ∈ I
              rw [map_add]
              exact I.add_mem (hf (Ideal.subset_span ⟨j, rfl⟩)) (hg (Ideal.subset_span ⟨j, rfl⟩))
            smul_mem' := fun a f hf => le_trans (mul_le a f) hf
          }
          let genericElement {r : ℕ} (g : Fin r → A) : MvPolynomial (Fin r) A :=
            Finset.sum Finset.univ fun i : Fin r =>
              (MvPolynomial.C (g i) : MvPolynomial (Fin r) A) * MvPolynomial.X (R := A) i
          let genericImage {r : ℕ} (g : Fin r → A) : Ideal (MvPolynomial (Fin r) A) := by
            classical
            exact Ideal.span (Set.range fun j =>
              (AddMonoidAlgebra.coeff (genericElement g)).sum fun d a =>
                MvPolynomial.monomial d (components j a))
          (∃ f : A, I = valueIdeal f) ↔
            imageIdeal delta = I ∧
              ∃ (r : ℕ) (g : Fin r → A), Ideal.span (Set.range g) = delta ∧
                ¬ ((genericImage g).colon
                  (↑(Ideal.map (MvPolynomial.C : A →+* MvPolynomial (Fin r) A)
                      (imageIdeal delta)) : Set (MvPolynomial (Fin r) A)) ≤
                  Ideal.map MvPolynomial.C (IsLocalRing.maximalIdeal A))

import Copositive.Paper10.CodePauli

/-!
# Pauli transforms of the trace numerators

The weighted Pauli expansion of the code projector is a conjugation for
the ordinary transform. In the shadow transform the conjugation acts on
the transpose of the projector, so the encoder on the right becomes its
entrywise complex conjugate. In both cases the trace pairing with the
projector is a sum of squared magnitudes.
-/

noncomputable section

namespace Copositive.Paper10.Pauli

open Matrix

variable {n L : ℕ}

/-- Weight the Pauli coefficients of P, without dividing by the physical dimension. -/
private def expansion (f : Word n → ℂ) (P : Matrix (Bits n) (Bits n) ℂ) :=
  ∑ y, (f y * trace ((W y)ᴴ * P)) • W y

private theorem expansion_apply (f : Word n → ℂ) (P : Matrix (Bits n) (Bits n) ℂ)
    (a b : Bits n) :
    expansion f P a b =
      ∑ d, ∑ c, (∑ y, f y * W y a b * star (W y c d)) * P c d := by
  simp only [expansion, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply,
    Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro y _
  ac_rfl

private theorem ordinary_expansion (x : Word n) (P : Matrix (Bits n) (Bits n) ℂ) :
    expansion (fun y => chi x y) P = (2 ^ n : ℂ) • (W x * P * (W x)ᴴ) := by
  apply Matrix.ext
  intro a b
  simp only [expansion_apply, ordinary_kernel, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro c _
  ac_rfl

private theorem shadow_expansion (x : Word n) (P : Matrix (Bits n) (Bits n) ℂ) :
    expansion (fun y => (chi x y : ℂ) * (-1) ^ wt y) P =
      (2 ^ n : ℂ) • (W (Fin.rev ∘ x) * Pᵀ * (W (Fin.rev ∘ x))ᴴ) := by
  apply Matrix.ext
  intro a b
  simp only [expansion_apply, shadow_kernel, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    conjTranspose_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ac_rfl

/-- Squared Hilbert-Schmidt norm on the logical space. -/
def mass (C : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (C i j)

theorem mass_nonneg (C : Matrix (Fin L) (Fin L) ℂ) : 0 ≤ mass C :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem mass_eq_trace (C : Matrix (Fin L) (Fin L) ℂ) :
    (mass C : ℂ) = trace (C * Cᴴ) := by
  simp only [mass, Complex.ofReal_sum, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj]

/-- Squared trace of each Pauli compression, before dividing by the square
of the logical dimension. -/
def numerator (V : Matrix (Bits n) (Fin L) ℂ) (x : Word n) : ℝ :=
  Complex.normSq (trace (Vᴴ * W x * V))

private theorem trace_expansion (f : Word n → ℂ) (V : Matrix (Bits n) (Fin L) ℂ) :
    trace (Vᴴ * expansion f (V * Vᴴ) * V) = ∑ y, f y * numerator V y := by
  simp only [expansion, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    trace_sum, trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro y _
  have h : trace ((W y)ᴴ * (V * Vᴴ)) = star (trace (Vᴴ * W y * V)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      trace_mul_cycle']
  rw [h, mul_assoc, numerator, Complex.normSq_eq_conj_mul_self, Complex.star_def]

private theorem trace_conjugation (A : Matrix (Bits n) (Bits n) ℂ)
    (V B : Matrix (Bits n) (Fin L) ℂ) :
    trace (Vᴴ * ((2 ^ n : ℂ) • (A * (B * Bᴴ) * Aᴴ)) * V) =
      2 ^ n * (mass (Vᴴ * A * B) : ℂ) := by
  rw [mass_eq_trace, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- The MacWilliams transform gives the unnormalized squared compression norm. -/
theorem ordinary_transform (V : Matrix (Bits n) (Fin L) ℂ) (x : Word n) :
    U (numerator V) x = mass (Vᴴ * W x * V) := by
  have h := trace_expansion (fun y => (chi x y : ℂ)) V
  rw [ordinary_expansion, trace_conjugation] at h
  rw [U, div_eq_iff (by positivity), mul_comm]
  apply Complex.ofReal_injective
  simpa using h.symm

/-- The shadow transform gives a squared norm with the conjugate encoder on the right. -/
theorem shadow_transform (V : Matrix (Bits n) (Fin L) ℂ) (x : Word n) :
    U (T (numerator V)) x = mass (Vᴴ * W (Fin.rev ∘ x) * Vᵀᴴ) := by
  have ht : (V * Vᴴ)ᵀ = Vᵀᴴ * Vᵀᴴᴴ := by
    rw [transpose_mul, conjTranspose_conjTranspose, conjTranspose_transpose_eq_transpose_conjTranspose]
  have h := trace_expansion (fun y => (chi x y : ℂ) * (-1) ^ wt y) V
  rw [shadow_expansion, ht, trace_conjugation] at h
  rw [U, div_eq_iff (by positivity), mul_comm]
  apply Complex.ofReal_injective
  simpa [T, mul_assoc] using h.symm

end Copositive.Paper10.Pauli

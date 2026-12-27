import Copositive.Paper10
import Copositive.TrustCheck

/-! Audit the numerical proof, intermediate statements and the full physical endpoint. -/

#audit_theorem Copositive.Paper10.Pauli.ordinary_kernel
#audit_theorem Copositive.Paper10.Pauli.shadow_kernel
#audit_theorem Copositive.Paper10.Pauli.ordinary_transform
#audit_theorem Copositive.Paper10.Pauli.shadow_transform
#audit_theorem Copositive.Paper10.code_enumerators
#audit_theorem Copositive.Paper10.code_shadow
#audit_theorem Copositive.Paper10.dual_pairing
#audit_theorem Copositive.Paper10.Shadow.exclude
#audit_theorem Copositive.Paper10.residueH_identity
#audit_theorem Copositive.Paper10.residueExp_identity
#audit_theorem Copositive.Paper10.short_distance
#audit_theorem Copositive.Paper10.Multiplier.residue_dual
#audit_theorem Copositive.Paper10.Multiplier.normalized_identity
#audit_theorem Copositive.Paper10.Fourier.slope_check
#audit_theorem Copositive.Paper10.Fourier.chord_check
#audit_theorem Copositive.Paper10.Fourier.geometry_check
#audit_theorem Copositive.Paper10.Fourier.radius_check
#audit_theorem Copositive.Paper10.Fourier.normalized_check
#audit_theorem Copositive.Paper10.Fourier.real_check
#audit_theorem Copositive.Paper10.Fourier.imaginary_check
#audit_theorem Copositive.Paper10.Fourier.angular_check
#audit_theorem Copositive.Paper10.Contour.certifiedX
#audit_theorem Copositive.Paper10.Contour.certifiedPolar
#audit_theorem Copositive.Paper10.Contour.certified_endpoint
#audit_theorem Copositive.Paper10.Contour.certifiedAngular
#audit_theorem Copositive.Paper10.Contour.certifiedNegativeG
#audit_theorem Copositive.Paper10.Contour.certifiedData
#audit_theorem Copositive.Paper10.Contour.certified
#audit_theorem Copositive.Paper10.Contour.certified_upper_endpoint
#audit_theorem Copositive.Paper10.Contour.certified_real_deriv
#audit_theorem Copositive.Paper10.Contour.certified_angular_bound
#audit_theorem Copositive.Paper10.Contour.certified_weight_zero
#audit_theorem Copositive.Paper10.Contour.certified_weight_one
#audit_theorem Copositive.Paper10.Contour.certified_potential_strict
#audit_theorem Copositive.Paper10.Contour.certified_family
#audit_theorem Copositive.Paper10.Contour.curve_lt
#audit_theorem Copositive.Paper10.Contour.uniform_inverse
#audit_theorem Copositive.Paper10.Contour.Data.window
#audit_theorem Copositive.Paper10.Contour.OffAxis.strict_of_inverse
#audit_theorem Copositive.Paper10.Contour.Window.saddle
#audit_theorem Copositive.Paper10.Contour.Window.generating
#audit_theorem Copositive.Paper10.Contour.Window.uniform_coefficients
#audit_theorem Copositive.Paper10.Contour.Window.cover
#audit_theorem Copositive.Paper10.Rate.uniform_scale
#audit_theorem Copositive.Paper10.SaddleContour.LogSaddle.uniform_padded
#audit_theorem Copositive.Paper10.SaddleContour.Generating.exterior
#audit_theorem Copositive.Paper10.Selection.select
#audit_theorem Copositive.Paper10.Selection.Cover.exterior_rate
#audit_theorem Copositive.Paper10.Selection.profiles_of_saddle
#audit_theorem Copositive.Paper10.Selection.local_profiles
#audit_theorem Copositive.Paper10.Contour.Data.local_profiles
#audit_theorem Copositive.Paper10.Tail.test_exists
#audit_theorem Copositive.Paper10.tailProfiles
#audit_theorem Copositive.Paper10.tail_distance
#audit_theorem Copositive.Paper10.tail_limsup
#audit_theorem Copositive.Paper10.assemble
#audit_theorem Copositive.Paper10.profiles
#audit_theorem Copositive.Paper10.dual_tests
#audit_theorem Copositive.Paper10.shadow_distance
#audit_theorem Copositive.Paper10.qubit_distance_uniform
#audit_theorem Copositive.Paper10.qubit_distance
#audit_theorem Copositive.Paper10.delta_lt_rains

namespace Paper10Contracts

open Copositive.Paper10 Filter Matrix

/-- An external caller supplies the physical isometries and scalar compressions.
Write out the tensor entries, alphabet, weight, quantifiers and constant independently. -/
theorem physical (N L d : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hL : ∀ k, 2 ≤ L k)
    (V : ∀ k, Matrix (Fin (N k) → Fin 2) (Fin (L k)) ℂ)
    (hV : ∀ k, (V k)ᴴ * V k = 1)
    (detect : ∀ k, ∀ x : Fin (N k) → Fin 4,
      (Finset.univ.filter fun i => x i ≠ 0).card < d k →
      ∃ c : ℂ, (V k)ᴴ * Matrix.of (fun a b : Fin (N k) → Fin 2 =>
        ∏ i, ((![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -1; 1, 0]]
          (x i) (a i) (b i) : ℤ) : ℂ)) * V k = c • (1 : Matrix (Fin (L k)) (Fin (L k)) ℂ)) :
    limsup (fun k => (d k : ℝ) / N k) atTop ≤ 30157254215770082444752 / 10 ^ 23 :=
  qubit_distance N L d hN hL fun k => ⟨V k, hV k, detect k⟩

theorem uniform (γ : ℝ) (hγ : 30157254215770082444752 / 10 ^ 23 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L d : ℕ, 2 ≤ L → IsCode n L d → (d : ℝ) / n < γ :=
  eventually_atTop.1 (qubit_distance_uniform hγ)

theorem simultaneous (γ : ℝ) (hγ : 30157254215770082444752 / 10 ^ 23 < γ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ L : ℕ, 2 ≤ L →
      ∃ f h : Word n → ℝ, (∀ x, 0 ≤ f x) ∧ (∀ x, 0 ≤ h x) ∧
        ∀ x, γ ≤ (wt x : ℝ) / n → U f x + U (T (U h)) x + f x / L < 0 :=
  eventually_atTop.1 (dual_tests hγ)

/-- Two constant basis words give a code at every positive length. The physical
hypotheses still admit a sequence with constant dimension. -/
theorem two_columns (n : ℕ) : IsCode (n+1) 2 1 := by
  let word (i : Fin 2) : Bits (n+1) := fun _ => i
  have hw : Function.Injective word := fun _ _ he => congrFun he 0
  let V : Matrix (Bits (n+1)) (Fin 2) ℂ := Matrix.of fun a i => if a = word i then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (word i)]
    · simp [V, Matrix.one_apply, hw.eq_iff]
    · intro b _ hb
      simp [V, hb]
    · simp
  refine ⟨V, hV, ?_⟩
  intro x hx
  have hx0 : x = 0 := by
    funext i
    by_contra hi
    have hpos : 0 < wt x :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    omega
  exact ⟨1, by rw [hx0, W_zero, Matrix.mul_one, hV, one_smul]⟩

end Paper10Contracts

#audit_theorem Paper10Contracts.two_columns
#audit_theorem Paper10Contracts.physical
#audit_theorem Paper10Contracts.uniform
#audit_theorem Paper10Contracts.simultaneous

/- A separately written client uses the Hermitian Y convention. -/
noncomputable section

namespace IndependentPaper10

open Filter Matrix

def hermitianLetter : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![1, 0; 0, -1], !![0, -Complex.I; Complex.I, 0]]

def error {n : ℕ} (x : Fin n → Fin 4) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ i, hermitianLetter (x i) (a i) (b i)

def phase : Fin 4 → ℂ := ![1, 1, 1, -Complex.I]

theorem phase_unit (i : Fin 4) : ‖phase i‖ = 1 := by
  fin_cases i <;> simp [phase]

theorem letter (j : Fin 4) (a b : Fin 2) :
    (Copositive.Paper10.pauli j a b : ℂ) = phase j * hermitianLetter j a b := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Copositive.Paper10.pauli, phase, hermitianLetter, Complex.I_mul_I]

theorem product {n : ℕ} (x : Fin n → Fin 4) :
    Copositive.Paper10.W x = (∏ i, phase (x i)) • error x := by
  ext a b : 1
  simp only [Copositive.Paper10.W, Matrix.of_apply, error, letter, Finset.prod_mul_distrib,
    Matrix.smul_apply, smul_eq_mul]

theorem fromEncoder {n L d : ℕ} (V : Matrix (Fin n → Fin 2) (Fin L) ℂ)
    (hV : Vᴴ * V = 1)
    (detect : ∀ x : Fin n → Fin 4, (Finset.univ.filter (fun i => x i ≠ 0)).card < d →
      ∃ c : ℂ, Vᴴ * error x * V = c • (1 : Matrix (Fin L) (Fin L) ℂ)) :
    Copositive.Paper10.IsCode n L d := by
  refine ⟨V, hV, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := detect x hx
  refine ⟨(∏ i, phase (x i)) * c, ?_⟩
  rw [product, Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul]

theorem physicalCaller (N L d : ℕ → ℕ) (V : ∀ j, Matrix (Fin (N j) → Fin 2) (Fin (L j)) ℂ)
    (lengths : Tendsto N atTop atTop) (dimensions : ∀ j, 2 ≤ L j)
    (orthogonal : ∀ j, (V j)ᴴ * V j = 1)
    (detect : ∀ j, ∀ x : Fin (N j) → Fin 4, (Finset.univ.filter (fun i => x i ≠ 0)).card < d j →
      ∃ c : ℂ, (V j)ᴴ * error x * V j = c • (1 : Matrix (Fin (L j)) (Fin (L j)) ℂ)) :
    limsup (fun j => (d j : ℝ) / (N j : ℝ)) atTop ≤ 30157254215770082444752 / 10 ^ 23 :=
  Copositive.Paper10.qubit_distance N L d lengths dimensions
    (fun j => fromEncoder (V j) (orthogonal j) (detect j))

theorem uniformCaller (γ : ℝ) (hγ : 30157254215770082444752 / (10 : ℝ) ^ 23 < γ) :
    ∀ᶠ n : ℕ in atTop, ∀ L d : ℕ, 2 ≤ L → ∀ V : Matrix (Fin n → Fin 2) (Fin L) ℂ, Vᴴ * V = 1 →
      (∀ x : Fin n → Fin 4, (Finset.univ.filter (fun i => x i ≠ 0)).card < d →
       ∃ c : ℂ, Vᴴ * error x * V = c • (1 : Matrix (Fin L) (Fin L) ℂ)) → (d : ℝ) / (n : ℝ) < γ := by
  filter_upwards [Copositive.Paper10.qubit_distance_uniform hγ] with n hn L d hL V hV hd
  exact hn L d hL (fromEncoder V hV hd)

end IndependentPaper10

#audit_theorem IndependentPaper10.phase_unit
#audit_theorem IndependentPaper10.letter
#audit_theorem IndependentPaper10.product
#audit_theorem IndependentPaper10.fromEncoder
#audit_theorem IndependentPaper10.physicalCaller
#audit_theorem IndependentPaper10.uniformCaller

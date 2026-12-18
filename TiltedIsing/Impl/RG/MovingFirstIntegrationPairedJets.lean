-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationQuadraticMoments
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesOrderedSupport
import Mathlib.Tactic

/-! # Physical quadratic jets of the moving signed coefficients

Lemma 5.27 [`lem:moving-first-integration`]. Read the quadratic part in the actual black–white
order, then take the zeroth and first Fourier moments of this kernel.
-/

public section
open Classical
open scoped ENNReal ComplexConjugate
namespace TiltedIsing.Impl.RG
variable [LinearOrder FieldOccurrence]

/-- The physical black field at zero and white field at displacement (x). -/
@[expose] def movingFirstStepPair (x : ℤ × ℤ) : Fin 2 → FieldOccurrence :=
  ![(0, (0, 0)), (1, x)]

private theorem movingFirstStepPair_injective (x : ℤ × ℤ) :
    Function.Injective (movingFirstStepPair x) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [movingFirstStepPair] at h ⊢

private theorem movingFirstStepPair_support (x : ℤ × ℤ) :
    Finset.univ.image (movingFirstStepPair x) = firstStepSelfEnergyPairSupport x := by
  simp [Fin.univ_succ, movingFirstStepPair, firstStepSelfEnergyPairSupport]

/-- The signed quadratic kernel in black–white order. -/
@[expose] noncomputable def movingFirstStepPairKernel
    (K : Finset FieldOccurrence → ℂ) (x : ℤ × ℤ) : ℂ :=
  initialEndpoint_orderedSupport K (movingFirstStepPair x)

/-- First physical momentum derivative, written as its convergent
Fourier moment in the indicated coordinate. -/
@[expose] noncomputable def movingFirstStepPairSlope
    (K : Finset FieldOccurrence → ℂ) (p : ℝ × ℝ) (a : Fin 2) : ℂ :=
  ∑' x : ℤ × ℤ, movingFirstStepPairKernel K x *
    Complex.exp (Complex.I * (momentumPairing p ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) *
    (Complex.I * ((if a = 0 then (x.1 : ℝ) else (x.2 : ℝ)) : ℂ))

private theorem movingFirstStepPairKernel_eq (K : Finset FieldOccurrence → ℂ) (x : ℤ × ℤ) :
    movingFirstStepPairKernel K x =
      initialEndpoint_orderingSign (movingFirstStepPair x) * K (firstStepSelfEnergyPairSupport x) := by
  have he : @Finset.image (Fin 2) FieldOccurrence
      (fun a b => LinearOrder.toDecidableEq a b) (movingFirstStepPair x) Finset.univ =
      Finset.univ.image (movingFirstStepPair x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  unfold movingFirstStepPairKernel initialEndpoint_orderedSupport
  rw [he, movingFirstStepPair_support]

private theorem movingFirstStepPair_sign_norm (x : ℤ × ℤ) :
    ‖initialEndpoint_orderingSign (movingFirstStepPair x)‖ = 1 := by
  obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ (movingFirstStepPair_injective x)
  rw [hσ]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]

private theorem movingFirstStepPair_coordinate_le (x : ℤ × ℤ) (a : Fin 2) :
    |if a = 0 then (x.1 : ℝ) else (x.2 : ℝ)| ≤ momentumNorm ((x.1 : ℝ), (x.2 : ℝ)) := by
  unfold momentumNorm
  by_cases h : a = 0
  · rw [if_pos h, ← Real.sqrt_sq_eq_abs (x.1 : ℝ)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.2 : ℝ)])
  · rw [if_neg h, ← Real.sqrt_sq_eq_abs (x.2 : ℝ)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x.1 : ℝ)])

/-- Uniform continuous quadratic jets on the same signed coefficients
as the endpoint and quartic bounds. -/
theorem movingFirstStep_pairedJets_of_anchoredNorm
    (a c : {x : ℝ // 0 < x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (K : Y → Finset FieldOccurrence → ℂ) (p : Y → ℝ × ℝ)
      (hK : ∀ S, Continuous fun y => K y S) (hp : Continuous p)
      (b : ℝ) (hb : 0 ≤ b)
      (hbound : ∀ y, anchoredKernelNorm (K y) a c ≤ ENNReal.ofReal b),
      (Continuous fun y => pairedKernelFourierSymbol (movingFirstStepPairKernel (K y)) (p y)) ∧
      (Continuous fun y a => movingFirstStepPairSlope (K y) (p y) a) ∧
      ∀ y, ‖pairedKernelFourierSymbol (movingFirstStepPairKernel (K y)) (p y)‖ ≤ C * b ∧
        ‖movingFirstStepPairSlope (K y) (p y)‖ ≤ C * b := by
  obtain ⟨C, hC, hmoment⟩ := movingFirstStep_quadraticFourierMoment_of_anchoredNorm a c 1
  refine ⟨C, hC, ?_⟩
  intro Y _ K p hK hp b hb hbound
  let sg x := initialEndpoint_orderingSign (movingFirstStepPair x)
  have hv := hmoment K p hK hp b hb hbound sg (fun x => by
    rw [movingFirstStepPair_sign_norm, pow_one]
    linarith [momentumNorm_nonneg ((x.1 : ℝ), (x.2 : ℝ))])
  have hs (j : Fin 2) := hmoment K p hK hp b hb hbound
    (fun x => sg x * (Complex.I * ((if j = 0 then (x.1 : ℝ) else (x.2 : ℝ)) : ℂ)))
    (fun x => by
      rw [norm_mul, movingFirstStepPair_sign_norm, one_mul, norm_mul, Complex.norm_I,
        one_mul, pow_one]
      have h := movingFirstStepPair_coordinate_le x j
      split_ifs at h ⊢ <;> simp only [Complex.norm_real, Real.norm_eq_abs] <;> linarith)
  have hvEq (y : Y) : pairedKernelFourierSymbol (movingFirstStepPairKernel (K y)) (p y) =
      ∑' x : ℤ × ℤ, K y (firstStepSelfEnergyPairSupport x) *
        Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) * sg x := by
    unfold pairedKernelFourierSymbol
    apply tsum_congr
    intro x
    rw [movingFirstStepPairKernel_eq]
    dsimp [sg]
    ring
  have hsEq (y : Y) (j : Fin 2) : movingFirstStepPairSlope (K y) (p y) j =
      ∑' x : ℤ × ℤ, K y (firstStepSelfEnergyPairSupport x) *
        Complex.exp (Complex.I * (momentumPairing (p y) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ)) *
        (sg x * (Complex.I * ((if j = 0 then (x.1 : ℝ) else (x.2 : ℝ)) : ℂ))) := by
    unfold movingFirstStepPairSlope
    apply tsum_congr
    intro x
    rw [movingFirstStepPairKernel_eq]
    dsimp [sg]
    ring
  refine ⟨?_, continuous_pi fun j => ?_, fun y => ⟨?_, ?_⟩⟩
  · simpa only [hvEq] using hv.1
  · simpa only [hsEq] using (hs j).1
  · rw [hvEq]
    exact hv.2 y
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hb)]
    intro j
    rw [hsEq]
    exact (hs j).2 y

/-- The first moments used in the quadratic readout are the derivatives
of the actual signed Fourier symbol in the two physical coordinates. -/
theorem movingFirstStepPairSlope_hasDerivAt
    (K : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm K a c < ⊤) (p : ℝ × ℝ) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => pairedKernelFourierSymbol (movingFirstStepPairKernel K)
      (if j = 0 then (t, p.2) else (p.1, t)))
      (movingFirstStepPairSlope K p j) (if j = 0 then p.1 else p.2) := by
  let u (x : ℤ × ℤ) : ℝ := if j = 0 then x.1 else x.2
  let k (t : ℝ) := if j = 0 then (t, p.2) else (p.1, t)
  let t₀ := if j = 0 then p.1 else p.2
  let V := movingFirstStepPairKernel K
  have hnorm (x : ℤ × ℤ) : ‖V x‖ = ‖K (firstStepSelfEnergyPairSupport x)‖ := by
    change ‖movingFirstStepPairKernel K x‖ = _
    rw [movingFirstStepPairKernel_eq, norm_mul, movingFirstStepPair_sign_norm, one_mul]
  have h₀ : Summable (fun x => ‖V x‖) := by
    simpa only [hnorm, pow_zero, mul_one] using
      firstStepSelfEnergyPair_firstCoordinate_moment_summable K a c _ hK.ne le_rfl 0
  have h₁ : Summable (fun x => ‖V x‖ * |u x|) := by
    by_cases hj : j = 0
    · simpa only [u, hj, ite_true, hnorm, pow_one] using
        firstStepSelfEnergyPair_firstCoordinate_moment_summable K a c _ hK.ne le_rfl 1
    · simpa only [u, hj, ite_false, hnorm, pow_one] using
        firstStepSelfEnergyPair_secondCoordinate_moment_summable K a c _ hK.ne le_rfl 1
  have hk : k t₀ = p := by
    rcases p with ⟨p₁, p₂⟩
    by_cases hj : j = 0 <;> simp [k, t₀, hj]
  let F (x : ℤ × ℤ) (t : ℝ) :=
    V x * Complex.exp (Complex.I * (momentumPairing (k t) ((x.1 : ℝ), (x.2 : ℝ)) : ℂ))
  have hF : HasDerivAt (fun t => ∑' x, F x t)
      (∑' x, F x t₀ * (Complex.I * (u x : ℂ))) t₀ := by
    apply hasDerivAt_tsum (y₀ := t₀) (g := F)
      (g' := fun x t => F x t * (Complex.I * (u x : ℂ))) h₁
    · intro x t
      have hlin : HasDerivAt (fun z : ℝ => momentumPairing (k z) ((x.1 : ℝ), (x.2 : ℝ)))
          (u x) t := by
        by_cases hj : j = 0
        · simpa [u, k, hj, momentumPairing] using
            (((hasDerivAt_id t).mul_const (x.1 : ℝ)).add_const (p.2 * (x.2 : ℝ)))
        · simpa [u, k, hj, momentumPairing, add_comm, mul_comm] using
            (((hasDerivAt_id t).mul_const (x.2 : ℝ)).add_const (p.1 * (x.1 : ℝ)))
      simpa only [F, mul_assoc] using
        (((hlin.ofReal_comp).const_mul Complex.I).cexp).const_mul (V x)
    · intro x t
      simp only [F, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]
    · apply h₀.of_norm_bounded
      intro x
      simp only [F, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, le_refl]
  by_cases hj : j = 0 <;>
    simpa only [F, hk, V, t₀, u, k, movingFirstStepPairSlope, pairedKernelFourierSymbol,
      hj, ite_true, ite_false] using hF

/-- For real signed coefficients, momentum reflection conjugates the
physical symbol and negates the conjugate of each linear jet. -/
theorem movingFirstStepPairJets_reflect
    (K : Finset FieldOccurrence → ℂ) (hK : ∀ S, conj (K S) = K S) (p : ℝ × ℝ) :
    pairedKernelFourierSymbol (movingFirstStepPairKernel K) (-p) =
        conj (pairedKernelFourierSymbol (movingFirstStepPairKernel K) p) ∧
    ∀ j, movingFirstStepPairSlope K (-p) j = -conj (movingFirstStepPairSlope K p j) := by
  have hreal x : conj (movingFirstStepPairKernel K x) = movingFirstStepPairKernel K x := by
    rw [movingFirstStepPairKernel_eq, map_mul, hK]
    obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign _ (movingFirstStepPair_injective x)
    rw [hσ, map_intCast]
  refine ⟨pairedKernelFourierSymbol_conj_of_real _ hreal p, ?_⟩
  intro j
  unfold movingFirstStepPairSlope
  rw [Complex.conj_tsum, ← tsum_neg]
  apply tsum_congr
  intro x
  have hx : momentumPairing (-p) ((x.1 : ℝ), (x.2 : ℝ)) =
      -momentumPairing p ((x.1 : ℝ), (x.2 : ℝ)) := by simp [momentumPairing]; ring
  rw [map_mul, map_mul, hreal, hx, ← Complex.exp_conj]
  by_cases h : j = 0 <;> simp [h, map_mul, neg_mul, mul_neg]

/-- Physical quadratic symbol in the Fermi convention of §5.4.1 [`sec:infrared-scales`].
With the black position anchored at zero, the negative white momentum
pairs with the reflected position of the signed lattice coefficient. -/
@[expose] noncomputable def movingFirstStepPhysicalPairSymbol
    (K : Finset FieldOccurrence → ℂ) (p : ℝ × ℝ) : ℂ :=
  pairedKernelFourierSymbol (movingFirstStepPairKernel K) p

/-- The physical derivative of the reflected lift is the first signed
Fourier moment at the physical momentum. -/
@[expose] noncomputable def movingFirstStepPhysicalPairSlope
    (K : Finset FieldOccurrence → ℂ) (p : ℝ × ℝ) (j : Fin 2) : ℂ :=
  movingFirstStepPairSlope K p j

/-- Physical jets of the literal signed kernel in the same Fourier
convention as its phased interaction. -/
theorem movingFirstStep_physicalPairedJets_of_anchoredNorm
    (a c : {x : ℝ // 0 < x}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : Type*} [TopologicalSpace Y]
      (K : Y → Finset FieldOccurrence → ℂ) (p : Y → ℝ × ℝ)
      (hK : ∀ S, Continuous fun y => K y S) (hp : Continuous p)
      (b : ℝ) (hb : 0 ≤ b)
      (hbound : ∀ y, anchoredKernelNorm (K y) a c ≤ ENNReal.ofReal b),
      (Continuous fun y => movingFirstStepPhysicalPairSymbol (K y) (p y)) ∧
      (Continuous fun y a => movingFirstStepPhysicalPairSlope (K y) (p y) a) ∧
      ∀ y, ‖movingFirstStepPhysicalPairSymbol (K y) (p y)‖ ≤ C * b ∧
        ‖movingFirstStepPhysicalPairSlope (K y) (p y)‖ ≤ C * b :=
  movingFirstStep_pairedJets_of_anchoredNorm a c

/-- Reflection for the physical paired symbol and its first derivatives. -/
theorem movingFirstStepPhysicalPairJets_reflect
    (K : Finset FieldOccurrence → ℂ) (hK : ∀ S, conj (K S) = K S) (p : ℝ × ℝ) :
    movingFirstStepPhysicalPairSymbol K (-p) = conj (movingFirstStepPhysicalPairSymbol K p) ∧
    ∀ j, movingFirstStepPhysicalPairSlope K (-p) j = -conj (movingFirstStepPhysicalPairSlope K p j) :=
  movingFirstStepPairJets_reflect K hK p

/-- The signed first moments are the physical Fourier derivatives. -/
theorem movingFirstStepPhysicalPairSlope_hasDerivAt
    (K : Finset FieldOccurrence → ℂ) (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm K a c < ⊤) (p : ℝ × ℝ) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => movingFirstStepPhysicalPairSymbol K
      (if j = 0 then (t, p.2) else (p.1, t)))
      (movingFirstStepPhysicalPairSlope K p j) (if j = 0 then p.1 else p.2) :=
  movingFirstStepPairSlope_hasDerivAt K a c hK p j

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFourierBand
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion

/-! # Charge exchange in the complete C.3 bare cumulant -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann

/-- The complete spatial covariance used before choosing retained slots is
skew in its two original bare occurrences. -/
theorem routeB_bareSpatialCovariance_skew {r m : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m) :
    let C := nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x
    ∀ i j, C j i = -C i j := by
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r m)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  change ∀ i j, nativeUVC3TopOccurrenceCovariance L hL top h M c c p p j i =
    -nativeUVC3TopOccurrenceCovariance L hL top h M c c p p i j
  intro i j
  by_cases hc : c i = c j
  · simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
    rw [ite_eq_left hc.symm, ite_eq_left hc, ← hc, ← neg_sub (p i) (p j), neg_neg]
    have h₀ := nativeUVC3TopSpatialBand_quarterTurn L hL top h M (c i) (p i - p j)
    have h₁ := nativeUVC3TopSpatialBand_quarterTurn L hL top h M (c i)
      ((p i - p j).2, -(p i - p j).1)
    have hp : (-(p i - p j).1, -(p i - p j).2) = -(p i - p j) := rfl
    rw [hp] at h₁
    rw [h₁, ← mul_assoc] at h₀
    have hphase : -(if c i then Complex.I else -Complex.I) *
        -(if c i then Complex.I else -Complex.I) = (-1 : ℂ) := by
      cases c i <;> simp [Complex.I_mul_I]
    rw [hphase, neg_one_mul] at h₀
    exact h₀.symm
  · simp [nativeUVC3TopOccurrenceCovariance, hc, Ne.symm hc]

/-- Exchanging the fast black and white generators preserves the complete
bare cumulant on the actual transported band. The retained probes can
be arbitrary and the ordered vertex labels are unchanged. -/
theorem routeB_bareSpatialCumulant_chargeExchange {r m d : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m)
    (X : Fin (r+m) → GaussianExternalAlgebra (Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r m))) d) :
    let C := nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x
    let ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := LinearMap.id
    gaussianCovarianceJointCumulant C
      (fun v => ExteriorAlgebra.map ((diracColourExchange _).prodMap ψ) (X v)) =
        gaussianCovarianceJointCumulant C X := by
  intro C ψ
  have hF := TiltedIsing.Impl.Transfer.gaussianCovarianceJointCumulant_map_of_functional
    C ((diracColourExchange _).prodMap ψ) ψ
    (externalCovarianceFunctional_naturality_of_invariant C _ ψ
      (gaussianCovarianceFunctional_colourExchange_of_skew C
        (routeB_bareSpatialCovariance_skew L hL top M h χ x))) X
  simpa [ψ, ExteriorAlgebra.map_id] using hF

end TiltedIsing.Impl.RG.Weak51.FiniteWindow

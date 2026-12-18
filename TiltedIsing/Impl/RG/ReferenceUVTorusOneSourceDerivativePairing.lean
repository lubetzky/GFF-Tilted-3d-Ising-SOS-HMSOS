-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOneSourceDerivativeProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceTraceProduct
import TiltedIsing.Impl.RG.ReferenceUVTraceProductSpeciesSplit

/-! # The restored quadratic coupling derivative with one source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- At one surviving source the coupling derivative pairs as the
opposite-source trace plus the two ordered quadratic–scalar products. -/
theorem referenceUV_torusRestoredOneSource_couplingDerivative_pair
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 1 → Bool) (φ : Fin 1 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace 1) (j : Fin 2 ⊕ Fin 1) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let u : Finset (Fin (2*1)) := Finset.univ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' : Fin 3 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let W (k : ℕ) β := referenceUV_torusRestoredCoefficient (r := k) L hL v χ β M h n j
    let P₀ := referenceUV_torusRestoredSourceSplitProduct (f₁ := 2) (f₂ := 0)
      (q₁ := 0) (q₂ := 1) r L hL M h n v χ
    let P₁ := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 2)
      (q₁ := 1) (q₂ := 0) r L hL M h n v χ
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; W (r+1) β]) =
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
        ∂[B; referenceUV_restoredLabeledSourceTrace L v
          (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n
            (referenceUV_keepSourcePair j))]) +
      (2 : ℂ) * ((∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; P₀ β j]) +
        (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; P₁ β j])) := by
  classical
  intro B u Q χ' W P₀ P₁
  let T := ReferenceUVSquareTorus L
  let I := Fin ((r+1)+3)
  let a : I := Fin.natAdd (r+1) (1 : Fin 3)
  let b : I := Fin.natAdd (r+1) (2 : Fin 3)
  let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
  let F (C D : Finset I) := ∫ z : T × T, v (z.1-z.2) • (K (insert a C) z * K (insert b D) z)
  let R := (monomialBasis 1).coord u
  have hu : u.card = 2 := by decide
  have h0 := referenceUV_torusRestored_couplingDerivative_readout (r := r)
    L hL M h n v hv hev χ φ hφ hb P u j
  have h1 := referenceUV_torusRestoredLabeledSourceTrace_readout (r := r)
    L hL M h n v hv hev χ φ hφ hb P u j
  have h2 := referenceUV_torusIntegratedBareCumulant_traceProduct (r := r)
    L hL M h n v hv hev χ φ hφ P
  have h3 := referenceUV_sum_bareLabelSubset (r := r) (q := 1) F
  have h4 := referenceUV_torusOneSourceLabeledProduct_pair
    r L hL M h n hM v hv hev χ φ hφ hb P u hu j
  dsimp only at h0 h1 h2 h3 h4
  change (↑(r+1) : ℂ) * (∑ β : Fin 2 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; W (r+1) β]) = _ at h0
  change (∑ β : Fin 2 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; referenceUV_restoredLabeledSourceTrace L v
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n (referenceUV_keepSourcePair j))]) =
    _ at h1
  rw [h0, h1]
  simp only [Nat.factorial_one, Nat.cast_one, mul_one]
  rw [h2]
  change (r.factorial : ℂ)⁻¹ * R (_ + ∑ U ∈ (Finset.univ.map (Fin.castAddEmb 3)).powerset,
      F U (Finset.univ.map (Fin.castAddEmb 3) \ U)) = _
  rw [h3, map_add, mul_add]
  exact congrArg (_ + ·) h4

end TiltedIsing.Impl.RG

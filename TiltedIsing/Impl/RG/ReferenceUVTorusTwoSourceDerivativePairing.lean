-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusTwoSourceDerivativeProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingSourceTraceProduct
import TiltedIsing.Impl.RG.ReferenceUVTraceProductSpeciesSplit

/-! # The restored scalar coupling derivative with two sources -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- With two surviving sources and no fermions, the coupling derivative
pairs as the opposite-source trace plus the symmetric scalar product. -/
theorem referenceUV_torusRestoredTwoSource_couplingDerivative_pair
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace 0) (j : Fin 0 ⊕ Fin 2) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let u : Finset (Fin (2*0)) := ∅
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let W (k : ℕ) β := referenceUV_torusRestoredCoefficient (r := k) L hL v χ β M h n j
    let prod := referenceUV_torusRestoredSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL M h n v χ
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; W (r+1) β]) =
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
        ∂[B; referenceUV_restoredLabeledSourceTrace L v
          (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n
            (referenceUV_keepSourcePair j))]) +
      (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod β j]) := by
  classical
  intro B u Q χ' W prod
  let T := ReferenceUVSquareTorus L
  let I := Fin ((r+2)+3)
  let a : I := Fin.natAdd (r+2) (1 : Fin 3)
  let b : I := Fin.natAdd (r+2) (2 : Fin 3)
  let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n v χ φ P
  let F (C D : Finset I) := ∫ z : T × T, v (z.1-z.2) • (K (insert a C) z * K (insert b D) z)
  let R := (monomialBasis 0).coord u
  have h0 := referenceUV_torusRestored_couplingDerivative_readout (r := r)
    L hL M h n v hv hev χ φ hφ hb P u j
  have h1 := referenceUV_torusRestoredLabeledSourceTrace_readout (r := r)
    L hL M h n v hv hev χ φ hφ hb P u j
  have h2 := referenceUV_torusIntegratedBareCumulant_traceProduct (r := r)
    L hL M h n v hv hev χ φ hφ P
  have h3 := referenceUV_sum_bareLabelSubset (r := r) (q := 2) F
  have h4 := referenceUV_torusTwoSourceLabeledProduct_pair
    r L hL M h n hM v hv hev χ φ hφ hb P j
  dsimp only at h0 h1 h2 h3 h4
  change (↑(r+1) : ℂ) * (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; W (r+1) β]) = _ at h0
  change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; referenceUV_restoredLabeledSourceTrace L v
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n (referenceUV_keepSourcePair j))]) =
    _ at h1
  rw [h0, h1]
  rw [h2]
  change ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * R (_ + ∑ U ∈ (Finset.univ.map (Fin.castAddEmb 3)).powerset,
      F U (Finset.univ.map (Fin.castAddEmb 3) \ U)) = _
  rw [h3, map_add, mul_add]
  exact congrArg (_ + ·) h4

end TiltedIsing.Impl.RG

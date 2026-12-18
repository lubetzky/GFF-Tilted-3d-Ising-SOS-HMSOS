-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCouplingReadout
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopDerivativeProducts

/-! # Tested signed coupling identities for the B and Y coefficients -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- At one surviving source the coupling derivative pairs as the
opposite-source trace plus the two ordered quadratic–scalar products. -/
theorem nativeUVC3TopFullOneSource_couplingDerivative_pair
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 1 → Bool) (φ : Fin 1 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace 1) (j : Fin 2 ⊕ Fin 1) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let u : Finset (Fin (2*1)) := Finset.univ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ' : Fin 3 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let W (k : ℕ) β := nativeUVC3TopFullCoefficient (r := k) L hL v top h M χ β j
    let P₀ := nativeUVC3TopFullSourceSplitProduct (f₁ := 2) (f₂ := 0)
      (q₁ := 0) (q₂ := 1) r L hL top h M v χ
    let P₁ := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 2)
      (q₁ := 1) (q₂ := 0) r L hL top h M v χ
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; W (r+1) β]) =
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
        ∂[B; referenceUV_restoredLabeledSourceTrace L v
          (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β
            (referenceUV_keepSourcePair j))]) +
      (2 : ℂ) * ((∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; P₀ β j]) +
        (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; P₁ β j])) := by
  classical
  intro B u Q χ' W P₀ P₁
  let T := ReferenceUVSquareTorus L
  let I := Fin ((r+1)+3)
  let a : I := Fin.natAdd (r+1) (1 : Fin 3)
  let b : I := Fin.natAdd (r+1) (2 : Fin 3)
  let K := nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
  let F (C D : Finset I) := ∫ z : T × T, v (z.1-z.2) • (K (insert a C) z * K (insert b D) z)
  let R := (monomialBasis 1).coord u
  have hu : u.card = 2 := by decide
  have hpair := nativeUVC3TopFullCoefficient_couplingDerivative_pair (r := r)
    L hL top h M ambient hh hambient v hv hev χ φ hφ hb P u j
  have hsplit := referenceUV_sum_bareLabelSubset (r := r) (q := 1) F
  have hproduct := nativeUVC3TopOneSourceLabeledProduct_pair
    r L hL top h M ambient hh hambient v hv hev χ φ hφ hb P u hu j
  dsimp only at hpair hproduct
  change _ = _ + ((r.factorial : ℂ) * ((1 : ℕ).factorial : ℂ))⁻¹ * R
    (∑ U ∈ (Finset.univ.map (Fin.castAddEmb 3)).powerset,
      F U (Finset.univ.map (Fin.castAddEmb 3) \ U)) at hpair
  rw [hsplit] at hpair
  simp only [Nat.factorial_one, Nat.cast_one, mul_one] at hpair
  rw [hproduct] at hpair
  exact hpair

/-- With two surviving sources and no fermions, the coupling derivative
pairs as the opposite-source trace plus the symmetric scalar product. -/
theorem nativeUVC3TopFullTwoSource_couplingDerivative_pair
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace 0) (j : Fin 0 ⊕ Fin 2) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let u : Finset (Fin (2*0)) := ∅
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let W (k : ℕ) β := nativeUVC3TopFullCoefficient (r := k) L hL v top h M χ β j
    let prod := nativeUVC3TopFullSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL top h M v χ
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; W (r+1) β]) =
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
        ∂[B; referenceUV_restoredLabeledSourceTrace L v
          (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' β
            (referenceUV_keepSourcePair j))]) +
      (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod β j]) := by
  classical
  intro B u Q χ' W prod
  let T := ReferenceUVSquareTorus L
  let I := Fin ((r+2)+3)
  let a : I := Fin.natAdd (r+2) (1 : Fin 3)
  let b : I := Fin.natAdd (r+2) (2 : Fin 3)
  let K := nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
  let F (C D : Finset I) := ∫ z : T × T, v (z.1-z.2) • (K (insert a C) z * K (insert b D) z)
  let R := (monomialBasis 0).coord u
  have hpair := nativeUVC3TopFullCoefficient_couplingDerivative_pair (r := r)
    L hL top h M ambient hh hambient v hv hev χ φ hφ hb P u j
  have hsplit := referenceUV_sum_bareLabelSubset (r := r) (q := 2) F
  have hproduct := nativeUVC3TopTwoSourceLabeledProduct_pair
    r L hL top h M ambient hh hambient v hv hev χ φ hφ hb P j
  dsimp only at hpair hproduct
  change _ = _ + ((r.factorial : ℂ) * ((2 : ℕ).factorial : ℂ))⁻¹ * R
    (∑ U ∈ (Finset.univ.map (Fin.castAddEmb 3)).powerset,
      F U (Finset.univ.map (Fin.castAddEmb 3) \ U)) at hpair
  rw [hsplit] at hpair
  rw [hproduct] at hpair
  exact hpair

end TiltedIsing.Impl.Reference

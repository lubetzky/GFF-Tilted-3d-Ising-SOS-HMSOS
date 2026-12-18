-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusQuadraticTracePairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedProductExterior
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductProjection
import TiltedIsing.Impl.RG.ReferenceUVTorusCouplingTraceProductOrder
import Mathlib.Tactic

/-! # The quartic coupling derivative with its spatial product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- The restored quartic coupling derivative is the trace plus the
finite sum of products of the two actual kernels with one source and
two fermions. The products have the exact coupling-order convolution. -/
theorem referenceUV_torusRestoredQuartic_couplingDerivative_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h+(n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 4) (j : Fin u.card ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
    let χ : Fin 2 → Bool := fun i => Fin.addCases (motive := fun _ => Bool)
      (Fin.elim0 : Fin 0 → Bool) (fun j : Fin 2 => decide (j = 0)) i
    let B := ContinuousLinearMap.mul ℝ ℂ
    let W (k : ℕ) (ω : Bool) (β : Fin 2 → Bool × Bool) :=
      referenceUV_torusRestoredCoefficient (r := k) L hL v (fun _ : Fin 1 => ω) β M h n (.inr 0)
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[B; referenceUV_torusRestoredCoefficient (r := r+1) L hL v (Fin.elim0 : Fin 0 → Bool) β M h n j]) =
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[B; referenceUV_restoredLabeledSourceTrace L v
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ β M h n (referenceUV_keepSourcePair j))]) +
    ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
      ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ φ) x
        ∂[B; referenceUV_restoredSourceProduct L v (W k true β₁) (W (r-k) false β₂)] := by
  classical
  intro Q φ χ B W
  let T := ReferenceUVSquareTorus L
  let K (k : ℕ) (ω : Bool) := referenceUV_torusOneMarkedCumulant (r := k)
    L hL M h n v (Fin.elim0 : Fin 0 → Bool) φ P ω
  let E := referenceUV_exteriorComponent (d := d) 2
  let A (k l : ℕ) := ∫ z : T × T, v (z.1-z.2) • (K k true z.1 * K l false z.2)
  let D (k l : ℕ) := ∫ z : T × T, v (z.1-z.2) • (E (K k true z.1) * E (K l false z.2))
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  have hE : Continuous E :=
    continuous_finset_sum _ (fun i _ => ((monomialBasis d).coord i.val).continuous_of_finiteDimensional.smul continuous_const)
  have hK (k : ℕ) (ω : Bool) : Continuous (K k ω) :=
    referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (Fin.elim0 : Fin 0 → Bool) φ P ω
  have hproject (k l : ℕ) : read (A k l) = read (D k l) := by
    have hi : Integrable (fun z : T × T => v (z.1-z.2) • (K k true z.1 * K l false z.2)) :=
      ((hv.comp (continuous_fst.sub continuous_snd)).smul
        (((hK k true).comp continuous_fst).mul ((hK l false).comp continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun z : T × T => v (z.1-z.2) • (E (K k true z.1) * E (K l false z.2))) :=
      ((hv.comp (continuous_fst.sub continuous_snd)).smul
        (((hE.comp (hK k true)).comp continuous_fst).mul
          ((hE.comp (hK l false)).comp continuous_snd))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold A D
    rw [← read.integral_comp_comm hi, ← read.integral_comp_comm hj]
    apply integral_congr_ae
    filter_upwards [] with z
    simp only [map_smul]
    apply congrArg (v (z.1-z.2) • ·)
    have he (k : ℕ) (ω : Bool) (x : T) : GrassmannEven (K k ω x) :=
      referenceUV_torusOneMarkedCumulant_even L hL M h n v hv hev
        (Fin.elim0 : Fin 0 → Bool) φ (fun i => Fin.elim0 i) P ω x
    have hs (k : ℕ) (ω : Bool) (x : T) : (monomialBasis d).coord ∅ (K k ω x) = 0 :=
      referenceUV_torusOneMarkedCumulant_scalar_zero k L hL M h n hM v hv hev P ω x
    exact referenceUV_quarticCoord_mul_eq_quadraticComponents _ _ (he k true z.1)
      (he l false z.2) (hs k true z.1) (hs l false z.2) u hu
  have hProd (k : ℕ) :
      (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ φ) x
        ∂[B; referenceUV_restoredSourceProduct L v (W k true β₁) (W (r-k) false β₂)]) =
      (k.factorial : ℂ)⁻¹ * ((r-k).factorial : ℂ)⁻¹ * read (D k (r-k)) := by
    have H := referenceUV_torusRestoredMarkedProduct_pair_exterior
      (r₁ := k) (r₂ := r-k) L hL M h n v hv hev (Fin.elim0 : Fin 0 → Bool)
      (Fin.elim0 : Fin 0 → Bool) φ φ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) u
      (.inr 0 : Fin 2 ⊕ Fin 1) (.inr 0 : Fin 2 ⊕ Fin 1) P
    have hχ (ω : Bool) : (fun i : Fin (0+1) => Fin.addCases (Fin.elim0 : Fin 0 → Bool)
        (fun _ : Fin 1 => ω) i) = fun _ => ω := by
      funext i
      refine Fin.addCases (motive := fun i => Fin.addCases (Fin.elim0 : Fin 0 → Bool)
        (fun _ : Fin 1 => ω) i = ω) ?_ ?_ i
      · intro j; exact Fin.elim0 j
      · intro j
        simp only [Fin.addCases_right]
    simp only [hχ, Nat.zero_add, Nat.factorial_one, Nat.cast_one, mul_one] at H
    exact H
  have h0 := referenceUV_torusRestoredZeroSource_couplingDerivative_readout r L hL M h n v hv hev P u j
  have h1 := referenceUV_torusRestoredLabeledSourceTrace_zeroSource_readout r L hL M h n v hv hev P u j
  have H := referenceUV_torusCoupling_eq_markedTraceProduct_order r L hL M h n v hv hev P
  dsimp only at H
  have H' := congrArg read H
  simp only [map_add, map_sum, map_nsmul] at H'
  dsimp only at h0 h1
  change (↑(r+1) : ℂ) * _ = _ + _
  rw [h0, h1]
  change (r.factorial : ℂ)⁻¹ * read _ = (r.factorial : ℂ)⁻¹ * read _ + _
  rw [H', mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hProd]
  have hk' : k ≤ r := by have a := Finset.mem_range.mp hk; omega
  have hF : (((r.choose k) : ℕ) : ℂ) * (k.factorial : ℂ) * ((r-k).factorial : ℂ) =
      (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hr : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have hleft : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hright : ((r-k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r-k)
  have hc : (r.factorial : ℂ)⁻¹ * (r.choose k : ℂ) =
      (k.factorial : ℂ)⁻¹ * ((r-k).factorial : ℂ)⁻¹ := by
    field_simp [hr, hleft, hright]
    exact hF
  change (r.factorial : ℂ)⁻¹ * (r.choose k • read (A k (r-k))) = _
  rw [nsmul_eq_mul, ← mul_assoc, hc, hproject]

end TiltedIsing.Impl.RG

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessSpatialKernel
public import TiltedIsing.Impl.RG.FirstTreesColourGauge
public import TiltedIsing.Impl.RG.TorusFirstStepExternalCumulants
import Mathlib.Tactic

/-! # Equal black and white degree of the first-integrated witness insertion (torus)

Lemma 5.47 [`lem:one-insertion-rg`] assumes that an insertion "has equal black and white degree in
each monomial"; the proof of Theorem 5.48 [`thm:interacting-witness-tail`] applies the lemma to the
insertion `Q_{x,s}` of Proposition 5.46 [`prop:witness-first-integration`]. The property is proved here for the exact spatial kernel of `Q_{x,s}`
(`witnessUnitSpatialKernel`, `Q_{x,s} = S_1 K₁` by `witnessFirstIntegrationQ_eq_unitSpatialOutput`), by
the colour-charge argument of the planar `MovingFirstIntegrationColourBalance` transported to the torus
carrier:

* every physical site vector has charge `t` (label `0`) or `t⁻¹` (label `1`) under the total colour map
  `torusTotalColourMap` (fast black `t⁻¹`, fast white `t` — the site vectors pair label `0` with
  the fast white generator — and external weight `t` on black outputs, `t⁻¹` on white outputs);
* each edge word has one label of each kind, so every pattern input is invariant
  (`torusPhysicalSiteInput_colourInvariant`), hence `Z` and `X_B` are;
* the fast Gaussian functional is invariant under the fast colour scaling
  (`firstTreeExternalCovarianceFunctional_colourScale`) and natural in the external generators
  (`torusFirstStep_fastFunctional_naturality_of_external`), so `E_C(e^Z)`, `E_C(X_B e^Z)` and the kernel
  are fixed by the external colour scaling;
* a fixed element has no monomial with unequal black and white counts (diagonal coordinate law
  `initialEndpoint_diagonal_coordinate` at `t = 2`).

No premise: the statement holds at every torus, twist, cutoff and generator weight, and needs no
invertibility (`Ring.inverse` of a non-unit is `0`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators FirstSourceGaussianBanach

noncomputable section

/-- External colour weights on the torus: `t` on black outputs, `t⁻¹` on white outputs. -/
def torusOutColourWeights {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) : Fin (2 * d) → ℂ :=
  fun j => if (out j).2 then t else t⁻¹

/-- The total colour map of the torus site convention. -/
def torusTotalColourMap (n : ℕ) {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) :
    (GeneratorSpace n × GeneratorSpace d) →ₗ[ℂ] (GeneratorSpace n × GeneratorSpace d) :=
  (gaussianDiagonalScale (gaussianColourWeights n t⁻¹)).prodMap
    (gaussianDiagonalScale (torusOutColourWeights out t))

/-- The charge of a physical site vector: `t` for label `0`, `t⁻¹` for label `1`. -/
theorem torusPhysicalSiteVector_colourMap {T : RGTorusShape} {d : ℕ} (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (t : ℂ) (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    torusTotalColourMap _ out t (torusFirstTreesPhysicalSiteVector T cut y rB rW out p) =
      (if p.2 = 0 then t else t⁻¹) • torusFirstTreesPhysicalSiteVector T cut y rB rW out p := by
  rcases p with ⟨i, b⟩
  by_cases hb : b = 0
  · subst hb
    simp only [torusTotalColourMap, torusFirstTreesPhysicalSiteVector, ite_true,
      LinearMap.prodMap_apply, gaussianDiagonalScale_white, inv_inv, Prod.smul_mk]
    congr 1
    funext j
    simp only [gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, torusOutColourWeights,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all
  · simp only [torusTotalColourMap, torusFirstTreesPhysicalSiteVector, hb, ite_false,
      LinearMap.prodMap_apply, gaussianDiagonalScale_black, Prod.smul_mk]
    congr 1
    funext j
    simp only [gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk, torusOutColourWeights,
      Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp_all

private theorem torus_list_prod_scalars {A : Type*} {Y : Type*} [Ring Y] [Algebra ℂ Y]
    (l : List A) (s : A → ℂ) (v : A → Y) :
    (l.map (fun a => s a • v a)).prod = (l.map s).prod • (l.map v).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- Every physical pattern input is invariant under the total colour map (`t ≠ 0`). -/
theorem torusPhysicalSiteInput_colourInvariant {T : RGTorusShape} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (t : ℂ) (ht : t ≠ 0) (P : RGTorusPattern T) (z : ℂ) :
    ExteriorAlgebra.map (torusTotalColourMap _ out t)
        (torusFirstTreesPhysicalSiteInput cut y rB rW out P z) =
      torusFirstTreesPhysicalSiteInput cut y rB rW out P z := by
  unfold torusFirstTreesPhysicalSiteInput
  rw [map_smul, map_list_prod, List.map_map]
  simp only [Function.comp_def, ExteriorAlgebra.map_apply_ι, torusPhysicalSiteVector_colourMap,
    map_smul]
  rw [torus_list_prod_scalars]
  have hs : ((torusFirstTreesPatternWord P).map
      (fun p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2 =>
        if p.2 = 0 then t else t⁻¹)).prod = 1 := by
    unfold torusFirstTreesPatternWord
    generalize P.1.toList = L
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, ih, mul_one]
      simp [torusFirstTreesPatternEdgeWord, mul_inv_cancel₀ ht]
  rw [hs, one_smul]

/-- The fast Gaussian functional intertwines the total colour map with the external colour scaling. -/
theorem torusExternalCovarianceFunctional_colourMap {n d : ℕ} {T : RGTorusShape}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) (ht : t ≠ 0)
    (F : GaussianExternalAlgebra n d) :
    externalCovarianceFunctional C (ExteriorAlgebra.map (torusTotalColourMap n out t) F) =
      ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
        (externalCovarianceFunctional C F) := by
  have he : torusTotalColourMap n out t =
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap
        (gaussianDiagonalScale (torusOutColourWeights out t))).comp
        (firstTreeExternalColourMap n d t⁻¹) := by
    apply LinearMap.ext
    intro v
    rfl
  rw [he, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  have h1 := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external C
    (gaussianDiagonalScale (torusOutColourWeights out t)))
    (ExteriorAlgebra.map (firstTreeExternalColourMap n d t⁻¹) F)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h1
  rw [h1]
  have h2 := LinearMap.congr_fun (firstTreeExternalCovarianceFunctional_colourScale (d := d) C t⁻¹
    (inv_ne_zero ht)) F
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h2
  rw [h2]

/-- An algebra endomorphism fixing `a` fixes `Ring.inverse a`. -/
theorem witness_map_ringInverse_of_fixed {A F : Type*} [Ring A] [FunLike F A A]
    [RingHomClass F A A] (f : F) {a : A} (ha : f a = a) :
    f (Ring.inverse a) = Ring.inverse a := by
  by_cases hu : IsUnit a
  · rw [witness_map_ringInverse f hu, ha]
  · rw [Ring.inverse_non_unit a hu, map_zero]

/-- Diagonal generator scalings commute. -/
theorem gaussianDiagonalScale_comm {d : ℕ} (a b : Fin (2 * d) → ℂ) :
    (gaussianDiagonalScale a).comp (gaussianDiagonalScale b) =
      (gaussianDiagonalScale b).comp (gaussianDiagonalScale a) := by
  apply LinearMap.ext
  intro v
  funext j
  simp only [LinearMap.comp_apply, gaussianDiagonalScale, LinearMap.coe_mk, AddHom.coe_mk]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The spatial kernel `K_c` is fixed by the external colour scaling, for every `t ≠ 0`. -/
theorem witnessSpatialKernel_colourInvariant {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) (ht : t ≠ 0) :
    ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
        (witnessSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out) =
      witnessSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
  let Z := witnessSpatialInteraction D β ξ hT cut y c out
  let XB := witnessSpatialInsertion D marked β hβ ξ hξ T hT x s hs cut y c out
  let Φ := ExteriorAlgebra.map (torusTotalColourMap n out t)
  let Ψ := ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
  have hZ : Φ Z = Z := by
    dsimp only [Φ, Z]
    unfold witnessSpatialInteraction
    rw [map_sum]
    exact Finset.sum_congr rfl (fun p _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out t ht _ _)
  have hXB : Φ XB = XB := by
    dsimp only [Φ, XB]
    unfold witnessSpatialInsertion
    rw [map_sum]
    exact Finset.sum_congr rfl (fun P _ =>
      torusPhysicalSiteInput_colourInvariant cut y _ _ out t ht _ _)
  have hexp : Φ (NormedSpace.exp Z) = NormedSpace.exp Z := by
    have h := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) Φ
      Φ.toLinearMap.continuous_of_finiteDimensional Z (by
        simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using
          (edist_lt_top Z 0))
    rw [h, hZ]
  have hA : Ψ (externalCovarianceFunctional C (NormedSpace.exp Z)) =
      externalCovarianceFunctional C (NormedSpace.exp Z) := by
    rw [← torusExternalCovarianceFunctional_colourMap C out t ht]
    exact congrArg _ hexp
  have hB : Ψ (externalCovarianceFunctional C (XB * NormedSpace.exp Z)) =
      externalCovarianceFunctional C (XB * NormedSpace.exp Z) := by
    rw [← torusExternalCovarianceFunctional_colourMap C out t ht]
    change externalCovarianceFunctional C (Φ (XB * NormedSpace.exp Z)) = _
    rw [map_mul, hXB, hexp]
  change Ψ (Ring.inverse (externalCovarianceFunctional C (NormedSpace.exp Z)) *
      externalCovarianceFunctional C (XB * NormedSpace.exp Z)) = _
  rw [map_mul, witness_map_ringInverse_of_fixed Ψ hA, hB]
  rfl

/-- The unit-weight kernel `K₁` is fixed by the external colour scaling, for every `t ≠ 0`. -/
theorem witnessUnitSpatialKernel_colourInvariant {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : ℂ) (ht : t ≠ 0) :
    ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out t))
        (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out) =
      witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out := by
  unfold witnessUnitSpatialKernel
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, gaussianDiagonalScale_comm,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    witnessSpatialKernel_colourInvariant D marked β hβ ξ hξ T hT x s hs cut y c out t ht]

/-- An element fixed by the external colour scaling at `t = 2` has equal black and white degree in
every monomial. -/
theorem spatialKernelColourBalanced_of_fixed {T : RGTorusShape} {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (z : Algebra d)
    (hz : ExteriorAlgebra.map (gaussianDiagonalScale (torusOutColourWeights out 2)) z = z) :
    SpatialKernelColourBalanced out z := by
  intro U hU
  have he := congrArg ((monomialBasis d).coord U) hz
  rw [initialEndpoint_diagonal_coordinate] at he
  have hp : (∏ j ∈ U, torusOutColourWeights out (2 : ℂ) j) =
      (2 : ℂ) ^ (U.filter (fun j => (out j).2 = true)).card *
        ((2 : ℂ)⁻¹) ^ (U.filter (fun j => ¬ (out j).2 = true)).card := by
    simp [torusOutColourWeights, Finset.prod_ite]
  have h1 : (∏ j ∈ U, torusOutColourWeights out (2 : ℂ) j) = 1 := by
    have h := he
    rw [← sub_eq_zero, ← sub_one_mul, mul_eq_zero] at h
    rcases h with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hU
  rw [hp] at h1
  set b := (U.filter (fun j => (out j).2 = true)).card
  set w := (U.filter (fun j => ¬ (out j).2 = true)).card
  have hw : (U.filter (fun j => (out j).2 = false)) = U.filter (fun j => ¬ (out j).2 = true) := by
    congr 1
    funext j
    simp
  rw [hw]
  have h2 : ((2 ^ b : ℕ) : ℂ) = ((2 ^ w : ℕ) : ℂ) := by
    push_cast
    have h3 : (2 : ℂ) ^ w ≠ 0 := pow_ne_zero _ two_ne_zero
    calc (2 : ℂ) ^ b = (2 : ℂ) ^ b * (2⁻¹) ^ w * 2 ^ w := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, mul_one]
      _ = 2 ^ w := by rw [h1, one_mul]
  exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective h2)

/-- `prop:witness-first-integration#equal-degree` on the torus: the exact spatial kernel `K₁` of
`Q_{x,s}` (`Q_{x,s} = S_1 K₁`, `witnessFirstIntegrationQ_eq_unitSpatialOutput`) has equal black and white
degree in every monomial. PROVEN, with no premise. -/
theorem witnessUnitSpatialKernel_colourBalanced {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    SpatialKernelColourBalanced out
      (witnessUnitSpatialKernel D marked β hβ ξ hξ T hT x s hs cut y c out) :=
  spatialKernelColourBalanced_of_fixed out _
    (witnessUnitSpatialKernel_colourInvariant D marked β hβ ξ hξ T hT x s hs cut y c out 2
      two_ne_zero)

end

end TiltedIsing.Impl.Transfer

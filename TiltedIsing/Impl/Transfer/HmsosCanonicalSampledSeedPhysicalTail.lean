-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusLift
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedExteriorMass
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTorusTail
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletRegularFibre
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExteriorBudget
import all TiltedIsing.Impl.RG.TorusFirstTreesPhysicalExternalFields
import TiltedIsing.Impl.Transfer.WitnessMarkedTorusExpansion
import Mathlib.Tactic

/-! # The exceptional UV tail in the physical projected exterior row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal

/-- The physical exterior map in any full output chart. Its two columns
are the exterior parts of the original black or white site words, with
the black sign of the patch convention removed. -/
@[expose] noncomputable def hmsosSampledUVPhysicalExteriorMap
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (rB rW : ℝ) : GeneratorSpace (torusFirstStepSiteCount T) →ₗ[ℂ] GeneratorSpace d :=
  let n := torusFirstStepSiteCount T
  let v := torusFirstTreesPhysicalSiteVector T cut y rB rW out
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ fun j =>
    if h : j.val < n then -(v (⟨j.val, h⟩, 0)).2
    else (v (⟨j.val - n, by
      have hj : j.val < 2 * n := j.isLt
      change j.val - n < n
      omega⟩, 1)).2

private theorem sampledUVPhysicalExteriorMap_black {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ)
    (i : Fin (torusFirstStepSiteCount T)) :
    hmsosSampledUVPhysicalExteriorMap cut y out rB rW (blackVector i) =
      -(torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)).2 := by
  simp only [blackVector, ← Pi.basisFun_apply, hmsosSampledUVPhysicalExteriorMap,
    Module.Basis.constr_basis, Fin.val_castLE, dite_eq_left i.isLt]

private theorem sampledUVPhysicalExteriorMap_white {T : RGTorusShape}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ)
    (i : Fin (torusFirstStepSiteCount T)) :
    hmsosSampledUVPhysicalExteriorMap cut y out rB rW (whiteVector i) =
      (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)).2 := by
  simp only [whiteVector, ← Pi.basisFun_apply, hmsosSampledUVPhysicalExteriorMap,
    Module.Basis.constr_basis, dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    Nat.add_sub_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- A projected torus UV tuple is the image of the very site cumulant
used in the exceptional-tail estimate. This equality holds before
applying a retained-mode readout, with its sign and connected factorial
unchanged (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVProjectedTorusTuple_eq_physicalExterior
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (rB rW : ℝ)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S)) :
    let n := torusFirstStepSiteCount T
    let a v := torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v)
    let Φ := hmsosSampledUVPhysicalExteriorMap cut y out rB rW
    let C := hmsosSampledUVSiteCovariance T y (sourceFastSetup fast z)
    let X v := ExteriorAlgebra.map
      ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id)
      (a v • hmsosSampledUVAtom (i.2 v))
    ∀ U, hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i =
      (monomialBasis d).coord U (ExteriorAlgebra.map Φ
        (((i.1 + 1).factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant C X)) := by
  intro n a Φ C X U
  let R := LinearMap.id (R := ℂ) (M := GeneratorSpace d)
  let C' := witnessMovingPhysicalSiteCovariance T fast z y
  let P v := torusFirstTreesInputPattern (i.2 v)
  let Y v := torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
    (torusFirstTreesPatchInputSign (P v) * a v)
  let L := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap Φ
  let G := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap R
  let K := (torusFirstStepSignedColourSwap n).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let J := (torusFirstStepSignedColourSwap n).prodMap R
  have hC : C.transpose = C' := by
    ext b s
    change hmsosSampledUVSiteCovariance T y (sourceFastSetup fast z) s b = _
    rw [← (rgBerezinCoordinateIndex T).symm_apply_apply s,
      ← (rgBerezinCoordinateIndex T).symm_apply_apply b, hmsosSampledUVSiteCovariance_eq_fastValue]
    simp only [C', witnessMovingPhysicalSiteCovariance, Matrix.of_apply, Equiv.apply_symm_apply,
      hmsosSampledUVFastValue, witnessMovingFastQuotient, hmsosStoppedMomentum]
  let B (j : Fin n) := (blackVector j, Φ (blackVector j))
  let W (j : Fin n) := (whiteVector j, Φ (whiteVector j))
  have hB (j : Fin n) : J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (j, 0)) = -B j := by
    apply Prod.ext
    · simp [J, torusFirstTreesPhysicalSiteVector, B]
    · change (torusFirstTreesPhysicalSiteVector T cut y rB rW out (j, 0)).2 =
        -hmsosSampledUVPhysicalExteriorMap cut y out rB rW (blackVector j)
      rw [sampledUVPhysicalExteriorMap_black, neg_neg]
  have hW (j : Fin n) : J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (j, 1)) = W j := by
    apply Prod.ext
    · simp [J, torusFirstTreesPhysicalSiteVector, W, show (1 : Fin 2) ≠ 0 by decide]
    · exact (sampledUVPhysicalExteriorMap_white cut y out rB rW j).symm
  have hword (v : Fin (i.1 + 1)) : ExteriorAlgebra.map L (X v) = ExteriorAlgebra.map J (Y v) := by
    change ExteriorAlgebra.map L (X v) = ExteriorAlgebra.map J
      (torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
        (torusFirstTreesPatchInputSign (P v) * a v))
    rw [torusFirstTrees_signedSiteInput_map cut y rB rW out (P v) (a v) J B W hB hW]
    unfold X
    rw [sampledUVAtom_eq_patternProduct]
    change ExteriorAlgebra.map L (ExteriorAlgebra.map _
      (a v • ((torusFirstTreesPatternWord (P v)).map _).prod)) = _
    rw [torusFirstTreesPatternWord, torusFirstTrees_patternEdgeList_word_product]
    simp only [map_smul, map_list_prod, List.map_map, Function.comp_def, map_mul, pair, psiB, psiW]
    congr 2
    apply List.map_congr_left
    intro e _
    have hι (u : GeneratorSpace n) :
        ExteriorAlgebra.map L (ExteriorAlgebra.map
          ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id)
          (ExteriorAlgebra.ι ℂ u)) = ExteriorAlgebra.ι ℂ (u, Φ u) := by
      rw [ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.map_apply_ι]
      rfl
    exact congrArg₂ (· * ·) (hι _) (hι _)
  have hcomp : K.comp G = J := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl rfl
  have hY : gaussianCovarianceJointCumulant C' Y =
      ExteriorAlgebra.map Φ (gaussianCovarianceJointCumulant C X) := by
    calc
      _ = gaussianCovarianceJointCumulant C' (fun v => ExteriorAlgebra.map G (Y v)) := by
        have h := torusFirstStep_fastCumulant_naturality_of_external C' R Y
        simpa only [R, ExteriorAlgebra.map_id, AlgHom.id_apply] using h.symm
      _ = gaussianCovarianceJointCumulant C (fun v => ExteriorAlgebra.map K
          (ExteriorAlgebra.map G (Y v))) := by
        rw [torusFirstStep_signedColourSwap_cumulant C, hC]
      _ = gaussianCovarianceJointCumulant C (fun v => ExteriorAlgebra.map L (X v)) := by
        congr 1
        funext v
        rw [hword, ← hcomp, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      _ = _ := torusFirstStep_fastCumulant_naturality_of_external C Φ X
  change ((i.1 + 1).factorial : ℂ)⁻¹ * (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant C' Y) = _
  rw [hY, map_smul, map_smul, smul_eq_mul]

/-- The physical exterior columns in the full signed quotient chart
have the same planar row budget, multiplied by their balance factors.
Only the common first-step constants enter this bound. -/
theorem hmsosSampledUVPhysicalExteriorMap_columnMass_le
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hext : ∀ k, K.externalMultiplier z k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (rB rW : ℝ) (j : Fin (2 * torusFirstStepSiteCount T)) :
    (∑ i, ‖hmsosSampledUVPhysicalExteriorMap cut y out rB rW (Pi.single j 1) i‖) ≤
      max |rB| |rW| * C.externalMass := by
  let n := torusFirstStepSiteCount T
  let v := torusFirstTreesPhysicalSiteVector T cut y rB rW out
  let Γ := rgPeriodLattice T.basis
  let m := torusFirstStepModeQuotientEquiv T
  let f := torusFirstStepActualExternalQuotientValue (T := T) cut y 0
  have hmass : (∑ q, ‖f q‖) ≤ C.externalMass := by
    simp_rw [f, torusFirstStep_actualExternalQuotient_norm_eq, sampledUVExterior_kernel_eq K z cut hext]
    have h := (sampledUVExterior_periodizedMass_le T y (a := 0) (b := C.externalExponent)
      le_rfl C.externalExponent_pos.le _ (K.external_summable z)).trans (K.external_mass z)
    simpa only [firstStepTorusWeightedNorm, zero_mul, Real.exp_zero, one_mul] using h
  have hB (x : Fin n) : (∑ j, ‖(v (x, 0)).2 j‖) = |rB| * ∑ q, ‖f q‖ := by
    let a := m (rgBerezinCoordinateIndex T x)
    calc
      _ = ∑ q : QuotientHexVertex Γ, if q.2 = true then |rB| * ‖f (m q.1 - a)‖ else 0 := by
        apply Fintype.sum_equiv out
        intro j
        by_cases h : (out j).2 = true <;>
          simp [v, torusFirstTreesPhysicalSiteVector, h, a, m, f]
      _ = |rB| * ∑ p : HexCoord ⧸ Γ, ‖f (m p - a)‖ := by
        rw [sum_coloured (fun p => |rB| * ‖f (m p - a)‖) true, Finset.mul_sum]
      _ = _ := by
        congr 1
        exact Fintype.sum_equiv (m.toEquiv.trans (Equiv.subRight a)) _ _ (fun _ => rfl)
  have hW (x : Fin n) : (∑ j, ‖(v (x, 1)).2 j‖) = |rW| * ∑ q, ‖f q‖ := by
    let a := m (rgBerezinCoordinateIndex T x)
    calc
      _ = ∑ q : QuotientHexVertex Γ, if q.2 = false then |rW| * ‖f (a - m q.1)‖ else 0 := by
        apply Fintype.sum_equiv out
        intro j
        by_cases h : (out j).2 = false <;>
          simp [v, torusFirstTreesPhysicalSiteVector, h, a, m, f]
      _ = |rW| * ∑ p : HexCoord ⧸ Γ, ‖f (a - m p)‖ := by
        rw [sum_coloured (fun p => |rW| * ‖f (a - m p)‖) false, Finset.mul_sum]
      _ = _ := by
        congr 1
        exact Fintype.sum_equiv (m.toEquiv.trans (Equiv.subLeft a)) _ _ (fun _ => rfl)
  rw [← Pi.basisFun_apply ℂ _ j, hmsosSampledUVPhysicalExteriorMap, Module.Basis.constr_basis]
  by_cases hj : j.val < n
  · rw [dite_eq_left hj]
    change (∑ i, ‖-(v (⟨j.val, hj⟩, 0)).2 i‖) ≤ _
    simp only [norm_neg, hB]
    exact mul_le_mul (le_max_left _ _) hmass (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((abs_nonneg rB).trans (le_max_left _ _))
  · rw [dite_eq_right hj]
    change (∑ i, ‖(v (⟨j.val - n, by
      have hj' : j.val < 2 * n := j.isLt
      change j.val - n < n
      omega⟩, 1)).2 i‖) ≤ _
    rw [hW]
    exact mul_le_mul (le_max_right _ _) hmass (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      ((abs_nonneg rW).trans (le_max_right _ _))

/-- The existing raw exceptional-tail mass bounds the full projected
physical tail at any degree weight whose product with the common column
budget fits inside the original degree weight. The bound is on each
centered signed tuple, with the connected factorial in the coefficient. -/
theorem hmsosSampledUVExceptionalTorus_projectedMass_le_of_rawMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (a : ι)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    (hext : ∀ k, K.externalMultiplier a k =
      firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (rB rW : ℝ) {q q₀ : ℝ} (hq : 0 ≤ q) (hweight : q * (max |rB| |rW| * C.externalMass) ≤ q₀)
    (E : Finset CoefficientRgEdge) (A : CoefficientRgFiniteSource E) (cutoff : ℝ) :
    let Δ (i : HmsosSampledUVTorusTuple T E) :=
      hmsosSampledUVTupleSource i.2 (torusFirstStepProjectSources T E A) - hmsosSampledUVTupleSource i.2 0
    let keep := (hmsosSampledUVRegularTorusSet T E cutoff)ᶜ
    (∑' i : HmsosSampledUVTorusTuple T E, if i ∈ keep then
      ∑ U, ENNReal.ofReal (q ^ U.card *
        ‖Δ i * hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i‖)
      else 0) ≤
    (∑' i : HmsosSampledUVTorusTuple T E, if i ∈ keep then
      ∑ U, ENNReal.ofReal (q₀ ^ U.card *
        ‖Δ i * hmsosSampledUVTupleCoefficient F β ξ T hT w y (sourceFastSetup fast z) i U‖)
      else 0) := by
  intro Δ keep
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ keep
  · simp only [ite_eq_left hi]
    let n := torusFirstStepSiteCount T
    let idₙ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
    let Φ := hmsosSampledUVPhysicalExteriorMap cut y out rB rW
    let V := (((i.1 + 1).factorial : ℂ)⁻¹ •
      gaussianCovarianceJointCumulant (hmsosSampledUVSiteCovariance T y (sourceFastSetup fast z))
        (fun v => ExteriorAlgebra.map (idₙ.prod idₙ)
          (torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v) • hmsosSampledUVAtom (i.2 v))))
    let X : Algebra n := Δ i • V
    let B := max |rB| |rW| * C.externalMass
    have hB : 0 ≤ B := mul_nonneg ((abs_nonneg rB).trans (le_max_left _ _)) C.externalMass_pos.le
    have hcol := hmsosSampledUVPhysicalExteriorMap_columnMass_le K a cut y hext out rB rW
    have hq₀ : 0 ≤ q₀ := (mul_nonneg hq hB).trans hweight
    simp only [hmsosSampledUVProjectedTorusTuple_eq_physicalExterior F β ξ hT w cut fast z y out rB rW i]
    change (∑ U, ENNReal.ofReal (q ^ U.card * ‖Δ i * (monomialBasis d).coord U (ExteriorAlgebra.map Φ V)‖)) ≤
      ∑ U, ENNReal.ofReal (q₀ ^ U.card * ‖Δ i * (monomialBasis n).coord U V‖)
    have hL (U : Finset (Fin (2 * d))) :
        Δ i * (monomialBasis d).coord U (ExteriorAlgebra.map Φ V) =
          (monomialBasis d).coord U (ExteriorAlgebra.map Φ X) := by simp [X, smul_eq_mul]
    have hR (U : Finset (Fin (2 * n))) :
        Δ i * (monomialBasis n).coord U V = (monomialBasis n).coord U X := by simp [X, smul_eq_mul]
    simp only [hL, hR, ← ENNReal.ofReal_sum_of_nonneg
      (fun U _ => mul_nonneg (pow_nonneg hq _) (norm_nonneg _)), ← ENNReal.ofReal_sum_of_nonneg
      (fun U _ => mul_nonneg (pow_nonneg hq₀ _) (norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    refine (hmsosSampledUVExteriorMap_weightedMass_le Φ hq hcol X).trans (Finset.sum_le_sum fun U _ => ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hq hB) hweight _) (norm_nonneg _)
  · simp only [ite_eq_right hi, le_refl]

/-- The exceptional torus contribution in the physical projected
row decays uniformly over the unit twists and all exterior positions.
At a common first-step family, any uniformly bounded balance factors
use the same positive degree weight (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVExceptionalTorus_projectedMass_le_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hparity : HoneycombTorusParitySignInput) (hexistence : FreeLiquidLawExistenceInput)
    (W : CoefficientRgCompactLiquidWeightSet) (M a R : ℝ) (hM : 0 < M) (ha : 0 < a) (hR : 0 ≤ R) :
    ∃ dmax > 0, ∀ (C : FirstStepFamilyConstants) (dmin : ℝ), 0 < dmin →
      ∃ c ρ q : ℝ, 0 < c ∧ 0 < ρ ∧ 0 < q ∧
      ∀ᶠ β : ℝ in atTop, let G := F.slice β
      ∀ (hβ : β ∈ G.betaRange) (E : Finset CoefficientRgEdge), ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ G.parameterRange)
        (_cert : RGCoefficientSplitCertificate G β hβ ξ hξ)
        (w : LiquidHoneycombWeights), w ∈ W.weights →
      dmin ≤ C.scale → C.scale ≤ dmax →
      ∀ (T : RGTorusShape) (hT : T ∈ G.tori), N ≤ (T.scale : ℕ) →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → (∀ i, ‖y i‖ = 1) →
      ∀ {ι : Type*} (K : FirstStepFamilyData ι C) (m : ι)
        (fast : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar),
        (∀ x, K.covariance.kernel m x = dressedSourceFastSpatialMatrixElement fast z x) →
        (sourceFastSetup fast z).mu = kasteleynSymbol w →
        (∀ k ∈ physicalMomentumFundamentalSquare,
          ‖movingFastCovarianceSymbol (sourceFastSetup fast z) k‖ ≤ M) →
      ∀ (cut : TorusFirstStepCutoff),
        (∀ k, K.externalMultiplier m k = firstStepFamilyPeriodicExternal
          cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k) →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ),
        |rB| ≤ R → |rW| ≤ R →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ ρ / ((E.card : ℝ) + 1) →
      let Aₜ := torusFirstStepProjectSources T E A
      (∑' i : HmsosSampledUVTorusTuple T E,
        if i ∈ (hmsosSampledUVRegularTorusSet T E a)ᶜ then
          ∑ U, ENNReal.ofReal (q ^ U.card *
            ‖(hmsosSampledUVTupleSource i.2 Aₜ - hmsosSampledUVTupleSource i.2 0) *
              hmsosSampledUVProjectedTorusTupleCoefficient G β ξ hT w cut fast z y out U rB rW i‖)
        else 0) ≤ ENNReal.ofReal (Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by
  obtain ⟨dmax, hdmax, h⟩ := hmsosSampledUVWeightedExceptionalTorus_le_of_externalInputs
    F hparity hexistence W M a hM ha
  refine ⟨dmax, hdmax, ?_⟩
  intro C dmin hdmin
  obtain ⟨c, ρ, q₀, hc, hρ, hq₀, h⟩ := h C dmin hdmin
  let B := 1 + R * C.externalMass
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hR C.externalMass_pos.le)
  let q := q₀ / B
  have hq : 0 < q := div_pos hq₀ hB
  refine ⟨c, ρ, q, hc, hρ, hq, ?_⟩
  filter_upwards [h] with β h
  intro G hβ E
  obtain ⟨N, hN⟩ := h hβ E
  refine ⟨N, ?_⟩
  intro ξ hξ cert w hw hdlo hdhi T hT hTN y hy hunit ι K m fast z hcov hμ hfast
    cut hext d out rB rW hrB hrW A hA Aₜ
  have hbalance : q * (max |rB| |rW| * C.externalMass) ≤ q₀ := by
    calc
      _ ≤ q * (R * C.externalMass) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (max_le hrB hrW) C.externalMass_pos.le) hq.le
      _ ≤ q * B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hq.le
      _ = q₀ := div_mul_cancel₀ _ hB.ne'
  exact (hmsosSampledUVExceptionalTorus_projectedMass_le_of_rawMass G β ξ hT w
    K m cut fast z y hext out rB rW hq.le hbalance E A a).trans
    (hN ξ hξ cert w hw hdlo hdhi T hT hTN y hy hunit K m fast z hcov hμ hfast A hA)

/-- Each projected mixed tuple is charge balanced before any source
factor or connected factorial is applied. This holds for the free edge
because its input word is one physical dimer with one field of each
colour (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosSampledUVProjectedTorusTuple_chargeBalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (w : LiquidHoneycombWeights)
    (cut : TorusFirstStepCutoff) (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar) (y : Fin 3 → ℂ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (rB rW : ℝ)
    {S : Finset (RGTorusEdgeOrbit T)} (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T S))
    (U : Finset (Fin (2 * d)))
    (hnz : hmsosSampledUVProjectedTorusTupleCoefficient F β ξ hT w cut fast z y out U rB rW i ≠ 0) :
    (U.filter (fun j => (out j).2 = true)).card = (U.filter (fun j => (out j).2 = false)).card := by
  let C := witnessMovingPhysicalSiteCovariance T fast z y
  let P v := torusFirstTreesInputPattern (i.2 v)
  let Y v := torusFirstTreesPhysicalSiteInput cut y rB rW out (P v)
    (torusFirstTreesPatchInputSign (P v) * torusFirstTreesInputBaseScalar F β ξ hT w y (i.2 v))
  have hfixed v : ExteriorAlgebra.map (torusTotalColourMap _ out 2) (Y v) = Y v :=
    torusPhysicalSiteInput_colourInvariant cut y rB rW out 2 two_ne_zero (P v) _
  have he := gaussianCovarianceJointCumulant_map_of_functional C (torusTotalColourMap _ out 2)
    (gaussianDiagonalScale (torusOutColourWeights out 2))
    (torusExternalCovarianceFunctional_colourMap C out 2 two_ne_zero) Y
  have hb := spatialKernelColourBalanced_of_fixed out (gaussianCovarianceJointCumulant C Y)
    (he.symm.trans (congrArg (gaussianCovarianceJointCumulant C) (funext hfixed)))
  exact hb U (fun h => hnz (by
    change ((i.1 + 1).factorial : ℂ)⁻¹ *
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant C Y) = 0
    rw [h, mul_zero]))

end TiltedIsing.Impl.Transfer

end

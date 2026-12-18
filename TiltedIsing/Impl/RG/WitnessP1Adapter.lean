-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessCards
public import TiltedIsing.Impl.Transfer.OneInsertionRgActual
public import TiltedIsing.Impl.Transfer.WitnessMovingOneInsertionBound
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
public import TiltedIsing.Impl.Transfer.WitnessCanonicalNormalizationEstimates
public import TiltedIsing.Impl.Grassmann.Relabel
import Mathlib.Topology.MetricSpace.Algebra

/-! # One-insertion adapter inputs

The five substantive inputs to the one-insertion constructor are
named here using the actual last-mode, determinant, endpoint-flow, and
insertion readout objects. The projection below records the part
available on one selected native physical member. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Lozenge Dimers Grassmann Transfer Packet3
open scoped Classical Topology _root_.TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

/-- Reindex the `Fin` enumeration of a finite carrier along an equivalence. -/
noncomputable def packet6RetainedFinReindex {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : Fin (Fintype.card α) ≃ Fin (Fintype.card β) :=
  (Fintype.equivFin α).symm.trans (e.trans (Fintype.equivFin β))

/-- The permutation comparing the two `Fintype.equivFin` orders, transported back to
the first `Fin` carrier. -/
noncomputable def packet6RetainedOrderPermutation {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) : Equiv.Perm (Fin (Fintype.card α)) :=
  (packet6RetainedFinReindex e).trans
    (finCongr (Fintype.card_congr e).symm)

/-- Functoriality of the paired Berezin readout under a finite reindexing. Each of the
black and white coordinate blocks contributes the sign of the permutation between the two
`Fintype.equivFin` orders; their product is the square of that sign. In particular the two
orientation signs cancel for the paired retained readout. -/
theorem packet6_berezin_reindexing_sign {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (X : Grassmann.Algebra (Fintype.card α)) :
    Grassmann.berezin (Fintype.card β)
        (Grassmann.relabel (packet6RetainedFinReindex e) X) =
      ((Equiv.Perm.sign (packet6RetainedOrderPermutation e) : ℤ) : ℂ) ^ 2 *
        Grassmann.berezin (Fintype.card α) X := by
  have hsign : Equiv.Perm.sign (packet6RetainedOrderPermutation e) = 1 ∨
      Equiv.Perm.sign (packet6RetainedOrderPermutation e) = -1 :=
    Int.units_eq_one_or _
  rw [Grassmann.berezin_relabel]
  rcases hsign with hsign | hsign <;> simp [hsign]

/-- The equivalence of fixed and moving retained indices induced directly by the cutoff
identity, before converting either carrier to a `Fin` enumeration. -/
noncomputable def packet6_movingSlowCarrierEquiv
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hcut : witnessMovingModeCutoff T y (sourceFastSetup F z) =
      torusFirstStepConvolutionCutoff T cut.cutoff y) :
    TorusFirstTreesSlowModeIndex T cut.cutoff y ≃
      FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z)) :=
  Equiv.subtypeEquivRight (fun i => by
    apply Iff.of_eq
    apply congrArg (fun u : ℝ => 0 < u)
    have hi := congrFun hcut i
    simpa [witnessMovingModeCutoff, torusFirstStepConvolutionCutoff] using hi.symm)

/-- Specialization of the finite reindexing law to the two retained carriers identified by
`packet6_movingSlowCarrier_eq_fixed`. -/
theorem packet6_movingSlowBerezin_reindexing_sign
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hcut : witnessMovingModeCutoff T y (sourceFastSetup F z) =
      torusFirstStepConvolutionCutoff T cut.cutoff y)
    (X : Grassmann.Algebra
      (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y))) :
    Grassmann.berezin
        (Fintype.card (FirstStepConvolutionSlow
          (witnessMovingModeCutoff T y (sourceFastSetup F z))))
        (Grassmann.relabel
          (packet6RetainedFinReindex (packet6_movingSlowCarrierEquiv cut y F z hcut)) X) =
      ((Equiv.Perm.sign (packet6RetainedOrderPermutation
          (packet6_movingSlowCarrierEquiv cut y F z hcut)) : ℤ) : ℂ) ^ 2 *
        Grassmann.berezin
          (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)) X :=
  packet6_berezin_reindexing_sign
    (packet6_movingSlowCarrierEquiv cut y F z hcut) X

/-- The retained field map is natural under a reindexing of its slow modes. -/
private theorem packet6_relabelGen_colorEquiv {k₁ k₂ : ℕ}
    (e : Fin k₁ ≃ Fin k₂) (v : Grassmann.GeneratorSpace k₁) :
    torusFirstStepGeneratorColorEquiv k₂ (Grassmann.relabelGen e v) =
      ((fun i => (torusFirstStepGeneratorColorEquiv k₁ v).1 (e.symm i)),
        (fun i => (torusFirstStepGeneratorColorEquiv k₁ v).2 (e.symm i))) := by
  apply Prod.ext <;> funext i
  · change Grassmann.relabelGen e v (i.castLE (by omega)) =
      (torusFirstStepGeneratorColorEquiv k₁ v).1 (e.symm i)
    have hidx : (Grassmann.relabelPerm e).symm (i.castLE (by omega)) =
        (e.symm i).castLE (by omega) := by
      apply (Grassmann.relabelPerm e).injective
      simp [Grassmann.relabelPerm_black]
    rw [Grassmann.relabelGen_apply, hidx]
    rfl
  · change Grassmann.relabelGen e v ⟨k₂ + i.val, by omega⟩ =
      (torusFirstStepGeneratorColorEquiv k₁ v).2 (e.symm i)
    have hidx : (Grassmann.relabelPerm e).symm ⟨k₂ + i.val, by omega⟩ =
        ⟨k₁ + (e.symm i).val, by omega⟩ := by
      apply (Grassmann.relabelPerm e).injective
      simp [Grassmann.relabelPerm_white]
    rw [Grassmann.relabelGen_apply, hidx]
    rfl

private theorem packet6_spatialOutput_reindex
    {T : RGTorusShape} {d k₁ k₂ : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (slow₁ : Fin k₁ ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (slow₂ : Fin k₂ ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (e : Fin k₁ ≃ Fin k₂)
    (he : ∀ i, slow₂ (e i) = slow₁ i)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    witnessSpatialOutputToEmbedding y rB rW slow₂ out =
      (Grassmann.relabelGen e).comp
        (witnessSpatialOutputToEmbedding y rB rW slow₁ out) := by
  apply LinearMap.ext
  intro v
  apply (torusFirstStepGeneratorColorEquiv k₂).injective
  simp only [LinearMap.comp_apply]
  rw [packet6_relabelGen_colorEquiv]
  apply Prod.ext <;> funext i
  · have hslow : slow₂ i = slow₁ (e.symm i) := by
      simpa using he (e.symm i)
    simp [witnessSpatialOutputToEmbedding, torusFirstStepGeneratorColorEquiv, hslow]
  · have hslow : slow₂ i = slow₁ (e.symm i) := by
      simpa using he (e.symm i)
    simp [witnessSpatialOutputToEmbedding, torusFirstStepGeneratorColorEquiv, hslow]

/-- If the retained integrand itself is transported by the same carrier equivalence, the two
orientation factors in the paired Berezin readout cancel. -/
theorem packet6_berezin_reindexing_eq_of_transport {α β : Type*}
    [Fintype α] [Fintype β] (e : α ≃ β)
    (X : Grassmann.Algebra (Fintype.card α))
    (Xm : Grassmann.Algebra (Fintype.card β))
    (hXm : Xm = Grassmann.relabel (packet6RetainedFinReindex e) X) :
    Grassmann.berezin (Fintype.card β) Xm =
      Grassmann.berezin (Fintype.card α) X := by
  rw [hXm]
  calc
    _ = ((Equiv.Perm.sign (packet6RetainedOrderPermutation e) : ℤ) : ℂ) ^ 2 *
        Grassmann.berezin (Fintype.card α) X := packet6_berezin_reindexing_sign e X
    _ = Grassmann.berezin (Fintype.card α) X := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (packet6RetainedOrderPermutation e)) with h | h
      · simp [h]
      · simp [h]
/-- Reusing the same spatial representative transports it by the algebra map induced by
the subtype equivalence. Thus its two retained orientation signs are the paired signs in
`packet6_movingSlowBerezin_reindexing_sign`. -/
theorem packet6_balancedRepresentative_transport_to_moving_reindexed
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hcut : witnessMovingModeCutoff T y (sourceFastSetup F z) =
      torusFirstStepConvolutionCutoff T cut.cutoff y)
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Grassmann.Algebra
      (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)))
    (q : ℝ) (hQ : HasBalancedSingleInsertionRepresentative cut y a c x Q q) :
    ∃ Qm : WitnessMovingRetainedAlgebra T y F z,
      HasBalancedMovingInsertionRepresentative cut y F z a c x Qm q ∧
      Qm = Grassmann.relabel
        (packet6RetainedFinReindex (packet6_movingSlowCarrierEquiv cut y F z hcut)) Q := by
  classical
  obtain ⟨d, out, K, hK, hbalanced, hnorm⟩ := hQ
  let e := packet6_movingSlowCarrierEquiv cut y F z hcut
  let σ := packet6RetainedFinReindex e
  let slowFixed : Fin (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)) ↪
      Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
    (Fintype.equivFin (TorusFirstTreesSlowModeIndex T cut.cutoff y)).symm.toEmbedding.trans
      (Function.Embedding.subtype _)
  let slowMoving := witnessMovingRetainedEmbedding T y (sourceFastSetup F z)
  have hslow (i : Fin (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y))) :
      slowMoving (σ i) = slowFixed i := by
    apply Fin.ext
    dsimp [slowMoving, slowFixed, witnessMovingRetainedEmbedding]
    simp [σ, packet6RetainedFinReindex, e, packet6_movingSlowCarrierEquiv]
  have hmap := packet6_spatialOutput_reindex y
    (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1)
    slowFixed slowMoving σ hslow out
  let Qm : WitnessMovingRetainedAlgebra T y F z :=
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1) slowMoving out) K
  refine ⟨Qm, ?_, ?_⟩
  · exact ⟨d, out, K, rfl, hbalanced, hnorm⟩
  · dsimp [Qm, Grassmann.relabel]
    rw [hmap, ← ExteriorAlgebra.map_comp_map]
    exact congrArg (ExteriorAlgebra.map (Grassmann.relabelGen σ)) hK

/-- Balanced representatives transport with exactly the same normalized Berezin integral on
the moving and fixed retained carriers. -/
theorem packet6_balancedRepresentative_transport_and_integral
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hcut : witnessMovingModeCutoff T y (sourceFastSetup F z) =
      torusFirstStepConvolutionCutoff T cut.cutoff y)
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Grassmann.Algebra
      (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)))
    (q : ℝ) (hQ : HasBalancedSingleInsertionRepresentative cut y a c x Q q) :
    ∃ Qm : WitnessMovingRetainedAlgebra T y F z,
      HasBalancedMovingInsertionRepresentative cut y F z a c x Qm q ∧
      Grassmann.berezin
        (Fintype.card (FirstStepConvolutionSlow
          (witnessMovingModeCutoff T y (sourceFastSetup F z)))) Qm =
      Grassmann.berezin
        (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)) Q := by
  obtain ⟨Qm, hQm, hmap⟩ := packet6_balancedRepresentative_transport_to_moving_reindexed
    cut y F z hcut a c x Q q hQ
  exact ⟨Qm, hQm, packet6_berezin_reindexing_eq_of_transport
    (packet6_movingSlowCarrierEquiv cut y F z hcut) Q Qm hmap⟩

noncomputable local instance packet6P1AlgebraTopologicalRing (n : ℕ) :
    IsTopologicalRing (Grassmann.Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Grassmann.Algebra n) inferInstance

noncomputable local instance packet6P1AlgebraFinite (n : ℕ) :
    FiniteDimensional ℂ (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalFinite n

noncomputable local instance packet6P1AlgebraNormedRing (n : ℕ) :
    NormedRing (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalRing n

noncomputable local instance packet6P1AlgebraNormedAlgebra (n : ℕ) :
    NormedAlgebra ℂ (Grassmann.Algebra n) :=
  TiltedIsing.Impl.RG.FirstSourceGaussianBanach.externalAlgebra n

noncomputable local instance packet6P1AlgebraNormedSpace (n : ℕ) :
    NormedSpace ℂ (Grassmann.Algebra n) :=
  NormedAlgebra.toNormedSpace (𝕜 := ℂ) (𝕜' := Grassmann.Algebra n)

noncomputable local instance packet6P1AlgebraBoundedSMul (n : ℕ) :
    IsBoundedSMul ℂ (Grassmann.Algebra n) :=
  NormedSpace.toIsBoundedSMul

noncomputable local instance packet6P1AlgebraContinuousSMul (n : ℕ) :
    ContinuousSMul ℂ (Grassmann.Algebra n) :=
  IsBoundedSMul.continuousSMul

noncomputable local instance packet6P1BerezinOperatorNorm :
    Norm (Grassmann.Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm

/-- The actual input bundle of the one-insertion bound at one `(β, ξ, T, w, y)`. Its fields are the
Props `zeroSource` (the last-mode datum), `action`, `determinant`,
`endpointFlow`, and `lastMode` (the common-prefactor insertion expansion
with scalar, remainder, and degree estimates) from
`OneInsertionRgActualInputs`. -/
abbrev Packet6WitnessP1ActualInputCards
    {Ξ : Type} [TopologicalSpace Ξ] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : RGAdmissible Ξ) (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (cutOf : RgCutoffFamily Ξ) (a c ρ M Cdet Cmark Cflow κ : ℝ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ D.tori)
    (w : NormalizedLiquidWeight) (y : Fin 3 → ℂ)
    (data : WitnessLastModeZeroSource T y (Dsp β ξ w.toLiquidHoneycombWeights)
      (Δ β ξ w.toLiquidHoneycombWeights)
      (firstIntegratedInsertionBerezin D β ξ T hT
        (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ)
    (A : ℕ → E →L[ℂ] E) (η : ℝ) : Prop :=
  OneInsertionRgActualInputs E D Dsp Δ cutOf a c ρ M Cdet Cmark Cflow κ
    β ξ T hT w y data A η

/-- Uniform named hinputs for every positive spatial exponent `a`; constants
may depend on `a`, but precede temperature, parameter, torus, weight, twist,
anchor, and insertion. -/
def Packet6WitnessP1ActualInputsForEveryPositiveA
    (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (cutOf : RgCutoffFamily (ℝ × ℝ)) (c : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a →
    ∃ (ρ M Cdet Cmark Cflow κ : ℝ),
      0 < Cdet ∧ 0 ≤ Cmark ∧ 0 ≤ κ ∧
      ∀ᶠ β : ℝ in atTop,
        let D := F.D.slice β
        ∀ _hβ : β ∈ D.betaRange, ∃ N : ℕ,
          ∀ (ξ : ℝ × ℝ), ξ ∈ D.parameterRange →
            ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ (T.scale : ℕ) →
              ∀ w ∈ K, ∀ (y : Fin 3 → ℂ), IsUnitTwist y →
                ∃ data : WitnessLastModeZeroSource T y
                  (Dsp β ξ w.toLiquidHoneycombWeights)
                  (Δ β ξ w.toLiquidHoneycombWeights)
                  (firstIntegratedInsertionBerezin D β ξ T hT
                    (cutOf β ξ T w.toLiquidHoneycombWeights y).cutoff y 1) ρ,
                ∃ (A : ℕ → ℂ →L[ℂ] ℂ) (η : ℝ),
                  Packet6WitnessP1ActualInputCards ℂ D Dsp Δ cutOf a c ρ M Cdet
                    Cmark Cflow κ β ξ T hT w y data A η

/-- Adapter from the named input statements to the exact family statement. This
keeps the `∀ a > 0` quantifier and selects the cutoff family fixed by the
 first-integration statement. -/
theorem packet6_witnessP1_of_actualInputCards
    (F : Family) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily (ℝ × ℝ)) (Δ : RgBulkScalarFamily (ℝ × ℝ))
    (c dcap : ℝ) (hc : 0 < c) (hdcap : 0 < dcap)
    (hinputs : Packet6WitnessP1ActualInputsForEveryPositiveA F K Dsp Δ
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c) :
    Packet6OneInsertionRgPremise F K Dsp Δ
      (witnessFirstStepQuantitativeCutoffFamily c dcap hc hdcap) c := by
  intro a ha
  obtain ⟨ρ, M, Cdet, Cmark, Cflow, κ, hCdet, hCmark, hκ, hactual⟩ := hinputs a ha
  let B := Cdet * Real.exp ρ * ‖(berezin 2).toContinuousLinearMap‖ *
    Real.exp M * ((1 + witnessLastModeBasisMass) * Cmark)
  have hB : 0 ≤ B := by
    have hmass : 0 ≤ witnessLastModeBasisMass :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hberezin : 0 ≤ ‖(berezin 2).toContinuousLinearMap‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    have hfactor : 0 ≤ (1 + witnessLastModeBasisMass) * Cmark :=
      mul_nonneg (by linarith) hCmark
    dsimp only [B]
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg hCdet.le (Real.exp_nonneg _)) hberezin)
        (Real.exp_nonneg _)) hfactor
  refine ⟨B + 1, by positivity, ?_⟩
  filter_upwards [hactual] with β hβ
  intro D hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hNT w hw y hy x q Q hQ
  obtain ⟨data, A, η, inputs⟩ := hN ξ hξ T hT hNT w hw y hy
  obtain ⟨Γ, force, scalar, hFlow⟩ := inputs.endpointFlow x q Q hQ
  have hq : 0 ≤ q := by
    obtain ⟨d, out, k, _, _, hn⟩ := hQ
    have hnonneg : 0 ≤ singleInsertionNorm out a c x k := by
      unfold singleInsertionNorm
      positivity
    exact hnonneg.trans hn
  have hbound := oneInsertionCoefficient_le_of_endpointFlow_and_torusLastMode
    data A Γ force scalar η Cflow q κ Cmark Cdet M hq hκ hCmark hCdet
    inputs.action inputs.determinant hFlow (fun _ => inputs.lastMode x q Q hQ)
  have hM := (rgDeletedDeterminantNormalization_pos T
    (Dsp β ξ w.toLiquidHoneycombWeights) (Δ β ξ w.toLiquidHoneycombWeights)).le
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) hq) hM)

/-- The exact selected-member torus statement for the native zero-source
readout. This alias keeps the physical setup and selected weight visible. -/
abbrev Packet6WitnessP1Packet3NativeAt
    {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    {F : RGAdmissible (ℝ × ℝ)} (hβ : β ∈ F.betaRange)
    (hξ : ξ ∈ F.parameterRange) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (Δ : ℂ) (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    (hT : T ∈ F.tori) (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L : ℝ) : Prop :=
  PhysicalT3NativeZeroSourceTorus hβ hξ P i z Δ u hT lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L

/-- The selected native torus statement supplies the zero-source datum,
its two zero locations, the last-mode action bound from its coefficient
estimates, and the deleted-determinant comparison on that native setup. -/
theorem packet6_witnessP1_packet3NativeFields_of_torusCard
    {β : ℝ} {ξ : ℝ × ℝ} {T : RGTorusShape}
    {F : RGAdmissible (ℝ × ℝ)} (hβ : β ∈ F.betaRange)
    (hξ : ξ ∈ F.parameterRange) {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (Δ : ℂ) (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j)
    (hT : T ∈ F.tori) (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L : ℝ)
    (hA : 0 ≤ A)
    (hNative : Packet6WitnessP1Packet3NativeAt hβ hξ P i z Δ u hT
      lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L) :
    ∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist),
      ∃ data : WitnessLastModeZeroSource T G.twist
        (rgDressedFourierDispersion (sourceFastSetup (P.fast i) z)) Δ
        (rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0)) ρ,
        data.plusZero = rgFourierProjection
          (physicalDispersionPlusCenter (sourceFastSetup (P.fast i) z)) ∧
        data.minusZero = rgFourierProjection
          (physicalDispersionMinusCenter (sourceFastSetup (P.fast i) z)) ∧
        ‖data.action‖ ≤ (A + S) *
          (‖pair (n := 2) 0 0‖ + ‖pair (n := 2) 1 1‖ +
            ‖pair (n := 2) 0 0 * pair (n := 2) 1 1‖) ∧
        (let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T *
            dispersionPressure (rgDressedFourierDispersion (sourceFastSetup (P.fast i) z)))
         Cdet⁻¹ * scale ≤ ‖deletedDeterminant (rgKasteleynModeBasis T.basis)
           (rgKasteleynModeShift T G.twist)
           (rgDressedFourierDispersion (sourceFastSetup (P.fast i) z))
           data.plusMode data.minusMode‖ ∧
         ‖deletedDeterminant (rgKasteleynModeBasis T.basis)
           (rgKasteleynModeShift T G.twist)
           (rgDressedFourierDispersion (sourceFastSetup (P.fast i) z))
           data.plusMode data.minusMode‖ ≤ Cdet * scale) := by
  intro G hy
  rcases hNative.2.2 G hy with
    ⟨frame, hf, selected, r, phase, rem, _, _, _, _, _, _, _, _, _, _, _, data,
      hplusZero, hminusZero, hplusMode, hminusMode, _, _, hdet, _, _, hcoeff, _⟩
  rcases hcoeff with ⟨up, um, v, haction, hbarePlus, hbareMinus, hsum, _, _, _⟩
  have hup : ‖up‖ ≤ S := by
    nlinarith [norm_nonneg up, norm_nonneg um, norm_nonneg v]
  have hum : ‖um‖ ≤ S := by
    nlinarith [norm_nonneg up, norm_nonneg um, norm_nonneg v]
  have hv : ‖v‖ ≤ A + S := by
    have hvS : ‖v‖ ≤ S := by
      nlinarith [norm_nonneg up, norm_nonneg um, norm_nonneg v]
    linarith
  have hplus : ‖(T.scale : ℂ) *
      (physicalT3TerminalDenominator G (movingNativeChart (P.O i z)) frame.J
        (u frame.J).1 (selected 0) /
        (1 + KernelChart.z (u frame.J).1)) + up‖ ≤ A + S := by
    exact (norm_add_le _ _).trans (add_le_add hbarePlus hup)
  have hminus : ‖(T.scale : ℂ) *
      (physicalT3TerminalDenominator G (movingNativeChart (P.O i z)) frame.J
        (u frame.J).1 (selected 1) /
        (1 + KernelChart.z (u frame.J).1)) + um‖ ≤ A + S := by
    exact (norm_add_le _ _).trans (add_le_add hbareMinus hum)
  have hAction := oneInsertionRg_actionBound_of_coefficients data
    ((T.scale : ℂ) *
      (physicalT3TerminalDenominator G (movingNativeChart (P.O i z)) frame.J
        (u frame.J).1 (selected 0) / (1 + KernelChart.z (u frame.J).1)) + up)
    ((T.scale : ℂ) *
      (physicalT3TerminalDenominator G (movingNativeChart (P.O i z)) frame.J
        (u frame.J).1 (selected 1) / (1 + KernelChart.z (u frame.J).1)) + um)
    v (A + S) haction hplus hminus hv
  refine ⟨data, hplusZero, hminusZero, hAction, ?_⟩
  simpa only [← hplusMode, ← hminusMode] using hdet

/-- Reuse the same spatial kernel to obtain the balanced representative
on its moving retained carrier. The cutoff carrier enters only in the output
map, so balance and the anchored norm are unchanged. -/
theorem packet6_balancedRepresentative_transport_to_moving
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (a c : ℝ) (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (Q : Algebra (Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)))
    (q : ℝ)
    (hQ : HasBalancedSingleInsertionRepresentative cut y a c x Q q) :
    ∃ Qm : WitnessMovingRetainedAlgebra T y F z,
      HasBalancedMovingInsertionRepresentative cut y F z a c x Qm q := by
  classical
  obtain ⟨d, out, K, -, hbalanced, hnorm⟩ := hQ
  let Qm : WitnessMovingRetainedAlgebra T y F z :=
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y
      (1 / Real.sqrt cut.cutoff.d.1) (Real.sqrt cut.cutoff.d.1)
      (witnessMovingRetainedEmbedding T y (sourceFastSetup F z)) out) K
  exact ⟨Qm, ⟨d, out, K, rfl, hbalanced, hnorm⟩⟩

/-- The moving and fixed retained slow-mode carriers agree after identifying
the cutoff on every shifted torus mode. -/
theorem packet6_movingSlowCarrier_eq_fixed
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hcut : witnessMovingModeCutoff T y (sourceFastSetup F z) =
      torusFirstStepConvolutionCutoff T cut.cutoff y) :
    FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z)) =
      TorusFirstTreesSlowModeIndex T cut.cutoff y := by
  rw [hcut]
  rfl

end
end TiltedIsing.Impl.RG.Weak51

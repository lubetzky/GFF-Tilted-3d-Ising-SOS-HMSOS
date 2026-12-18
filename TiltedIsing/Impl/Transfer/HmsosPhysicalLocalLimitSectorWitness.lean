-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessAverage
public import TiltedIsing.Impl.Transfer.PhysicalHmsosRgMatching
public import TiltedIsing.Impl.Transfer.PhysicalPalmDiagonalLaw
public import TiltedIsing.Impl.RG.HmsosRgMarkedWitnessBoundsSixClass

/-! # Reindexing the interacting witness probability

Theorem 5.48 [`thm:interacting-witness-tail`]; §6.2.3 [`sec:hmsos-rooting`].
The normalizer and event numerator use the same sector-restricted
matching comparison.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Every bad reconstruction witness belongs to the physical six-class
family at the same enlargement constant as the RG witness tail. This
uses only its geometry, so a witness of zero activity is included. -/
theorem hmsosReconstructionWitnessEvent_subset_sixClass :
    ∃ cW : ℝ, 0 < cW ∧ ∀ᶠ β : ℝ in atTop, ∃ hR : 2 ≤ historyRadius β,
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ),
        historyRadius β ≤ cW * flatTorusSystole n Θ₁ Θ₂ →
        φ ∈ hmsosReconstructionWitnessEvent β hR x s →
        ∃ W : Finset (PeriodicTile n Θ₁ Θ₂),
          periodicTilePattern n Θ₁ Θ₂ W ∈
            markedWitnessFamily hmsosRgSixClassConstant β n Θ₁ Θ₂ ∧
          x ∈ periodicPatternSupport n Θ₁ Θ₂ W ∧ s ≤ W.card := by
  obtain ⟨cW, _, hcW, hfamily, _⟩ := Classical.choose_spec hmsosRgInput_checkMarked
  refine ⟨cW, hcW, ?_⟩
  filter_upwards [hfamily] with β hβ
  obtain ⟨hR, hβ⟩ := hβ
  refine ⟨hR, ?_⟩
  intro n Θ₁ Θ₂ φ x s hs hW
  rcases hW with ⟨D, _, hD, hb, hx, hsize⟩
  exact ⟨_, (hβ n Θ₁ Θ₂ φ hs).2 D hD hb, hx, hsize⟩

/-- The physical volume-selected reference carrier is exactly the
prescribed orientation-count sector on the quotient honeycomb. -/
theorem hmsosGammaCompatible_iff_orientationCounts
    (n Θ₁ Θ₂ : ℕ+) (M : TorusTiling n Θ₁ Θ₂) :
    M ∈ gammaCompatible n Θ₁ Θ₂ ↔
      ∀ i : Fin 3, lozengeCount n Θ₁ Θ₂ M i = physicalTorusOrientationCounts n Θ₁ Θ₂ i := by
  rw [← exactSector_orientationCounts n Θ₁ Θ₂ M]
  constructor
  · intro h p
    have hp := congrArg (fun c : Cube => c.2.2) (h p)
    change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p) =
      -(p.1 * (Θ₁ : ℕ)) - p.2 * (Θ₂ : ℕ) at hp
    change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p) =
      -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ))
    rw [hp]
    ring
  · intro h p
    have hp := h p
    change matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p) =
      -(p.1 * (Θ₁ : ℕ) + p.2 * (Θ₂ : ℕ)) at hp
    change ((diagonalPeriods n Θ₁ Θ₂ p).1 +
        matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p),
      (diagonalPeriods n Θ₁ Θ₂ p).2 +
        matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p),
      matchingHeight (physicalMatchingEquiv n Θ₁ Θ₂ M) (diagonalPeriods n Θ₁ Θ₂ p)) = _
    rw [hp, diagonalPeriods_apply]
    ext <;> simp [physicalPeriods] <;> ring

/-- Physical sector witness probability on the complete reference
marginal. Every witness test is on its volume-selected reference. -/
def hmsosPhysicalReferenceWitnessProbability {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : ℝ :=
  ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    physicalHmsosSectorMass β M * interactingWitnessIndicator
      (physicalHmsosMatchingReference M ∈ hmsosReconstructionWitnessEvent β hR x s)

/-- Read a reference-only predicate under the actual complete-orbit
diagonal Gibbs law. The common atom reindexing preserves the normalizer
and sums the complete fiber at each physical reference. -/
theorem hmsosPhysicalReferenceEvent_real
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (P : RootingVolumeTorusTiling n Θ₁ Θ₂ → Prop) :
    (physicalPalmDiagonalMeasure β (fun q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ =>
      decide (P ((rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂ q).1)))).real
      {a : PhysicalPalmDiagonalData Bool | a.2 = true} =
      ∑' M, physicalHmsosSectorMass β M * interactingWitnessIndicator (P M) := by
  let e := rootingVolumeOrbitExactPreimageEquiv n Θ₁ Θ₂
  let d (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : Bool := decide (P (e q).1)
  let E : Set (PhysicalPalmDiagonalData Bool) := {a | a.2 = true}
  have he : MeasurableSet E := measurable_snd (measurableSet_singleton true)
  let w (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :=
    physicalPalmJointWeight β q * interactingWitnessIndicator (P (e q).1)
  have hw₀ (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) : 0 ≤ physicalPalmJointWeight β q := by
    rw [← Quotient.out_eq q, physicalPalmJointWeight_mk]
    exact Real.exp_nonneg _
  have hw : Summable w := by
    refine (physicalPalmJointWeight_sum β hβ n Θ₁ Θ₂).1.of_nonneg_of_le ?_ ?_
    · intro q
      unfold w interactingWitnessIndicator
      split_ifs <;> simp [hw₀]
    · intro q
      unfold w interactingWitnessIndicator
      split_ifs <;> simp [hw₀]
  have hm (q : PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂) :
      ENNReal.ofReal (physicalPalmJointWeight β q) *
        Measure.dirac (physicalPalmDiagonalObservation d q) E = ENNReal.ofReal (w q) := by
    rw [Measure.dirac_apply' _ he]
    by_cases hP : P (e q).1 <;>
      simp [E, d, physicalPalmDiagonalObservation, hP, w, interactingWitnessIndicator]
  have hsum : ∑' q, w q = ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      physicalHmsosCompleteFiberPartition β M * interactingWitnessIndicator (P M) := by
    let f (a : RootingVolumeExactPreimageSum n Θ₁ Θ₂) :=
      physicalHmsosHeightClassWeight β n Θ₁ Θ₂ a.2.1 * interactingWitnessIndicator (P a.1)
    have hf (a : RootingVolumeExactPreimageSum n Θ₁ Θ₂) : w (e.symm a) = f a := by
      have hq : e.symm a = Quotient.mk _ a.2.1 := rfl
      unfold w f
      rw [e.apply_symm_apply, hq, physicalPalmJointWeight_mk]
    have hsf : Summable f := (hw.comp_injective e.symm.injective).congr hf
    rw [← e.symm.tsum_eq w]
    simp_rw [hf]
    rw [hsf.tsum_sigma']
    · apply tsum_congr
      intro M
      change (∑' H : {H : PhysicalHmsosHeightClass n Θ₁ Θ₂ //
        H ∈ rootingT1Preimages n Θ₁ Θ₂ M}, physicalHmsosHeightClassWeight β n Θ₁ Θ₂ H.1 *
          interactingWitnessIndicator (P M)) = _
      exact tsum_mul_right
    · intro M
      exact hsf.comp_injective (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  have hZ := (physicalHmsosDiagonalSectorPartition_pos β hβ n Θ₁ Θ₂).le
  change (physicalPalmDiagonalMeasure β d).real E = _
  rw [Measure.real, physicalPalmDiagonalMeasure, Measure.smul_apply, Measure.sum_apply _ he]
  simp only [Measure.smul_apply, smul_eq_mul, hm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by
    unfold w interactingWitnessIndicator
    split_ifs <;> simp [hw₀]) hw,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ,
    ENNReal.toReal_ofReal (tsum_nonneg fun q => by
      unfold w interactingWitnessIndicator
      split_ifs <;> simp [hw₀]), hsum, ← tsum_mul_left]
  apply tsum_congr
  intro M
  unfold physicalHmsosSectorMass
  ring

/-- Reindex both the event and its normalizer through the same sector
equivalence. The event is a predicate on the volume-selected reference. -/
theorem hmsosPhysicalSectorEvent_eq_of_sectorEquiv
    {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (coeff : RGTorusPattern T → ℝ) (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (s : ℕ) (P : RootingVolumeTorusTiling n Θ₁ Θ₂ → Prop)
    (e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃
      {M : RGTorusPerfectEdgeMatching T //
        (fun i => (M.1.filter (fun a => a.2 = i)).card) =
          physicalTorusOrientationCounts n Θ₁ Θ₂})
    (hweight : ∀ M, rgTorusPatternCompletion coeff (e M).val.val =
      physicalHmsosCompleteFiberPartition β M)
    (hevent : ∀ M, interactingWitnessEvent family x s (e M).val.val ↔
      P M) :
    interactingWitnessSectorProbability coeff
        (physicalTorusOrientationCounts n Θ₁ Θ₂) family x s =
      ∑' M, physicalHmsosSectorMass β M * interactingWitnessIndicator (P M) := by
  let S : Set (RGTorusPerfectEdgeMatching T) :=
    {M | (fun i => (M.1.filter (fun a => a.2 = i)).card) =
      physicalTorusOrientationCounts n Θ₁ Θ₂}
  let e' : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃ S := e
  let w (M : RGTorusPerfectEdgeMatching T) := rgTorusPatternCompletion coeff M.1
  let f (M : RGTorusPerfectEdgeMatching T) :=
    interactingWitnessIndicator (interactingWitnessEvent family x s M.1)
  have hsector (M : RGTorusPerfectEdgeMatching T) :
      interactingWitnessSectorWeight coeff (physicalTorusOrientationCounts n Θ₁ Θ₂) M =
        S.indicator w M := by
    by_cases hM : M ∈ S
    · rw [Set.indicator_of_mem hM]
      exact ite_eq_left hM
    · rw [Set.indicator_of_notMem hM]
      exact ite_eq_right hM
  have hden : (∑' M : RGTorusPerfectEdgeMatching T,
      interactingWitnessSectorWeight coeff (physicalTorusOrientationCounts n Θ₁ Θ₂) M) =
      physicalHmsosDiagonalSectorPartition β n Θ₁ Θ₂ := by
    simp_rw [hsector]
    rw [← tsum_subtype S w, ← e'.tsum_eq (fun a : S => w a.1)]
    simp_rw [w, e', hweight]
    exact (physicalHmsos_completeFiberPartition_sum β hβ n Θ₁ Θ₂).2
  have hnum : (∑' M : RGTorusPerfectEdgeMatching T,
      interactingWitnessSectorWeight coeff (physicalTorusOrientationCounts n Θ₁ Θ₂) M * f M) =
      ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂, physicalHmsosCompleteFiberPartition β M *
        interactingWitnessIndicator
          (P M) := by
    simp_rw [hsector]
    simp_rw [← Set.indicator_mul_left]
    rw [← tsum_subtype S (fun M => w M * f M), ← e'.tsum_eq (fun a : S => w a.1 * f a.1)]
    simp_rw [w, f, e', hweight, hevent]
  unfold interactingWitnessSectorProbability
  change (∑' M, interactingWitnessSectorWeight coeff
    (physicalTorusOrientationCounts n Θ₁ Θ₂) M * f M) / _ = _
  rw [hnum, hden, ← tsum_div_const]
  apply tsum_congr
  intro M
  unfold physicalHmsosSectorMass
  ring

/-- Reindex both the event and its normalizer through the same sector
equivalence. The hypotheses identify the completion and the actual
geometric witness indicator on each physical matching. -/
theorem hmsosPhysicalReferenceWitnessProbability_eq_of_sectorEquiv
    {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hβ : 0 < β)
    (hR : 2 ≤ historyRadius β)
    (coeff : RGTorusPattern T → ℝ) (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis))
    (y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ)
    (e : RootingVolumeTorusTiling n Θ₁ Θ₂ ≃
      {M : RGTorusPerfectEdgeMatching T //
        (fun i => (M.1.filter (fun a => a.2 = i)).card) =
          physicalTorusOrientationCounts n Θ₁ Θ₂})
    (hweight : ∀ M, rgTorusPatternCompletion coeff (e M).val.val =
      physicalHmsosCompleteFiberPartition β M)
    (hevent : ∀ M, interactingWitnessEvent family x s (e M).val.val ↔
      physicalHmsosMatchingReference M ∈ hmsosReconstructionWitnessEvent β hR y s) :
    interactingWitnessSectorProbability coeff
        (physicalTorusOrientationCounts n Θ₁ Θ₂) family x s =
      hmsosPhysicalReferenceWitnessProbability β hR y s :=
  hmsosPhysicalSectorEvent_eq_of_sectorEquiv β hβ coeff family x s
    (fun M => physicalHmsosMatchingReference M ∈ hmsosReconstructionWitnessEvent β hR y s)
    e hweight hevent

end
end TiltedIsing.Impl.Transfer
end

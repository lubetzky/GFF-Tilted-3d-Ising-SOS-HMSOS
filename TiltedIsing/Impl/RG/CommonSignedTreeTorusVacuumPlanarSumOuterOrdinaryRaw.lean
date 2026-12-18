-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterOrdinaryEnvelope
public import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
import TiltedIsing.Impl.RG.MovingFirstIntegrationSignedTranslation
import TiltedIsing.Impl.RG.MovingFirstIntegrationColourBalance
import Mathlib.Tactic

/-! # The absolute outer ordinary degree budget on the physical carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann
open scoped ENNReal

variable {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
  {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
  {C : FirstStepFamilyConstants}
  (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
  (K : FirstStepFamilyData ι C) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
  (sites : ℕ ≃ HexCoord) (y : ι)

/-- Sum the absolute original outer rows at each nonconstant support. -/
@[expose] noncomputable def vacuumPlanarOuterOrdinaryEnvelope (S : Finset FieldOccurrence) : ℂ :=
  if S.Nonempty then
    (∑' i, ‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S‖ : ℝ)
  else 0

variable [order : LinearOrder FieldOccurrence]

include order

private theorem vacuumPlanar_ordinaryTuple_norm_independent (sites' : ℕ ≃ HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :
    ‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S‖ =
      ‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites' i S‖ := by
  by_cases hp : FirstTreePhysicalSupport S
  · let n (s : ℕ ≃ HexCoord) := firstTreeSupportWindowSize s S
    let sign (s : ℕ ≃ HexCoord) := initialEndpoint_supportSign s S
    have hsign (s : ℕ ≃ HexCoord) : ‖sign s‖ = 1 := by
      have hinj : Function.Injective (initialEndpoint_windowTuple s (n s)
          (firstTreeWindowLabels s (n s) S)) :=
        (firstTreeWindowOutput_injective s _).comp (Finset.orderEmbOfFin _ rfl).injective
      obtain ⟨σ,hσ⟩ := initialEndpoint_orderingSign_isSign _ hinj
      unfold sign initialEndpoint_supportSign
      rw [hσ]
      rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
    have h (s : ℕ ≃ HexCoord) :
        ‖movingFirstStepSignedGlobalCoefficient Q L M K y 1 s i S‖ =
        ‖firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 s i S‖ := by
      have hS := firstTreePhysicalSupport_subset_window s S hp
      have hU := firstTreeWindowLabels_image s (n s) S hS
      have he := initialEndpoint_windowInteraction_coordinate s (n s)
        (firstStepFamilyCanonicalSourceSeriesTerm Q L M K y (fun _ => 1) 1 (firstTreeWindowSite s (n s)) i)
        (firstTreeWindowLabels s (n s) S)
      rw [hU] at he
      unfold movingFirstStepSignedGlobalCoefficient movingFirstStepSignedWindowCoefficient
        firstStepFamilySourceGlobalCoefficient firstStepFamilySourceWindowCoefficient
      rw [ite_eq_left hp, ite_eq_left hp]
      change ‖_‖ = ‖(monomialBasis (n s)).coord _ _‖
      rw [he, norm_mul]
      change _ * ‖sign s‖ = _
      rw [hsign, mul_one, Module.Basis.coord_apply]
    rw [← h sites, ← h sites',
      movingFirstStepSignedGlobalCoefficient_independent Q L M K y 1 sites sites' i S]
  · simp [firstStepFamilySourceGlobalCoefficient,hp]

/-- Translation reindexes the ungrouped absolute rows before summation. -/
theorem vacuumPlanarOuterOrdinaryEnvelope_translate (z : HexCoord) (S : Finset FieldOccurrence) :
    vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y (S.image (firstBulkFieldTranslation z)) =
      vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y S := by
  unfold vacuumPlanarOuterOrdinaryEnvelope
  by_cases hn : S.Nonempty
  · rw [ite_eq_left (hn.image _), ite_eq_left hn]
    let c (s : ℕ ≃ HexCoord) := firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 s
    let S' := S.image (firstBulkFieldTranslation z)
    change ((∑' i, ‖c sites i S'‖ : ℝ) : ℂ) = _
    rw [← (firstBulkTupleTranslation z).tsum_eq (fun i => ‖c sites i S'‖)]
    congr 1
    apply tsum_congr
    intro i
    rw [vacuumPlanar_ordinaryTuple_norm_independent Q K L M sites y (firstBulkSitesTranslation z sites)]
    exact congrArg norm (firstStepFamilySourceGlobalCoefficient_translate Q L L M M K y
      (fun _ => 1) 1 sites z i S)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

/-- Color balance holds for the absolute ordinary envelope, because it
holds on every original coefficient before summing its norm. -/
theorem vacuumPlanarOuterOrdinaryEnvelope_unbalanced (S : Finset FieldOccurrence)
    (hS : ¬ InitialEndpointBalancedSupport S) :
    vacuumPlanarOuterOrdinaryEnvelope Q K L M sites y S = 0 := by
  unfold vacuumPlanarOuterOrdinaryEnvelope
  by_cases hp : FirstTreePhysicalSupport S
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hp)
    have hc₀ := initialEndpoint_window_colourCount sites d U 0
    have hc₁ := initialEndpoint_window_colourCount sites d U 1
    rw [him] at hc₀ hc₁
    have hfilter (b : Fin 4) (v : FieldOccurrence) : v.1 = b ↔ v.1.val = b.val := Fin.ext_iff
    have hu : (U.filter (fun j => j.val < d)).card ≠ (U.filter (fun j => ¬ j.val < d)).card := by
      intro he
      apply hS
      unfold InitialEndpointBalancedSupport
      simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, ite_false,
        Nat.one_ne_zero, hfilter] using hc₀.trans (he.trans hc₁.symm)
    have hz (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
      firstStepFamilyCanonicalSourceSeriesTerm_unbalanced Q K y L M (fun _ => 1) 1
        (firstTreeWindowSite sites d) i U hu
    have hzero (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
        firstStepFamilySourceGlobalCoefficient Q L M K y (fun _ => 1) 1 sites i S = 0 := by
      simpa only [firstStepFamilySourceGlobalCoefficient, hp, ite_true,
        firstStepFamilySourceWindowCoefficient, d, U] using hz i
    simp only [hzero, norm_zero, tsum_zero, Complex.ofReal_zero, ite_self]
  · simp [firstStepFamilySourceGlobalCoefficient,hp]

end TiltedIsing.Impl.RG.Packet3


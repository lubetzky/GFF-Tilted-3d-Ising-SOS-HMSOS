-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularPhysicalRow
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFAlternating
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import TiltedIsing.Impl.RG.MovingFirstIntegrationColourBalance
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesBalance
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedProjection
import Mathlib.Tactic

/-! # Charge balance before summing the physical bulk rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

/-- Each planar moving tuple coefficient vanishes at an unbalanced
physical support. Charge balance holds before cancellations between
different lifted tuples (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingSignedGlobalCoefficient_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (S : Finset FieldOccurrence) (hS : ¬ InitialEndpointBalancedSupport S) :
    movingFirstStepSignedGlobalCoefficient Q L M D member r sites i S = 0 := by
  unfold movingFirstStepSignedGlobalCoefficient
  split_ifs with h
  · let d := firstTreeSupportWindowSize sites S
    let U := firstTreeWindowLabels sites d S
    have him : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S h)
    have hc₀ := initialEndpoint_window_colourCount sites d U 0
    have hc₁ := initialEndpoint_window_colourCount sites d U 1
    rw [him] at hc₀ hc₁
    have hfilter (b : Fin 4) (v : FieldOccurrence) : v.1 = b ↔ v.1.val = b.val := Fin.ext_iff
    have hu : (U.filter (fun j => j.val < d)).card ≠
        (U.filter (fun j => ¬ j.val < d)).card := by
      intro he
      apply hS
      unfold InitialEndpointBalancedSupport
      simpa only [Fin.isValue, Fin.val_zero, Fin.val_one, ite_true, ite_false,
        Nat.one_ne_zero, hfilter] using hc₀.trans (he.trans hc₁.symm)
    have hzero := firstStepFamilyCanonicalSourceSeriesTerm_unbalanced Q D member L M (fun _ => 1) r
      (firstTreeWindowSite sites d) i U hu
    unfold movingFirstStepSignedWindowCoefficient
    have he := initialEndpoint_windowInteraction_coordinate sites d
      (firstStepFamilyCanonicalSourceSeriesTerm Q L M D member (fun _ => 1) r
        (firstTreeWindowSite sites d) i) U
    rw [Module.Basis.coord_apply] at hzero
    rw [him, hzero, zero_mul] at he
    exact he
  · rfl

/-- In positive-degree physical rows, unequal colour counts kill every
term of the planar bulk series, including its size-truncated regular part
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_movingBulkRowTerm_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (p : (Fin (n + 1) → rgPeriodLattice T.basis) × FirstTreeInputTupleIndex FirstTreeCanonicalInput)
    (hbal : (Finset.univ.filter fun j => q.1 j = true).card ≠
      (Finset.univ.filter fun j => q.1 j = false).card) :
    lastMode_movingBulkRowTerm Q L M D member r sites T y n q p = 0 := by
  let Γ := rgPeriodLattice T.basis
  let x : Fin (n + 2) → HexCoord :=
    Fin.cons 0 (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, p.1))
  let v j := torusFirstStepImageOutputOccurrence (x j, q.1 j)
  let S := Finset.univ.image v
  change _ * (initialEndpoint_orderingSign v *
    movingFirstStepSignedGlobalCoefficient Q L M D member r sites p.2 S) = 0
  by_cases hv : Function.Injective v
  · have hc₀ (j : Fin (n + 2)) : (v j).1 = 0 ↔ q.1 j = false := by
      cases h : q.1 j <;> simp [v, h, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
    have hc₁ (j : Fin (n + 2)) : (v j).1 = 1 ↔ q.1 j = true := by
      cases h : q.1 j <;> simp [v, h, torusFirstStepImageOutputOccurrence, firstTreePlanarOccurrence]
    have hS : ¬ InitialEndpointBalancedSupport S := by
      intro hb
      apply hbal
      unfold InitialEndpointBalancedSupport at hb
      dsimp only [S] at hb
      rw [Finset.filter_image, Finset.filter_image,
        Finset.card_image_of_injective _ hv, Finset.card_image_of_injective _ hv] at hb
      simpa only [Function.comp_apply, hc₀, hc₁] using hb.symm
    rw [lastMode_movingSignedGlobalCoefficient_unbalanced Q L M D member r sites p.2 S hS,
      mul_zero, mul_zero]
  · have hz : initialEndpoint_orderingSign v = 0 := by
      simpa only [initialEndpoint_orderedSupport, mul_one] using
        initialEndpoint_orderedSupport_repeated (fun _ => 1) v hv
    rw [hz, zero_mul, mul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The regular planar support coefficient is zero when the physical
support has unequal colour counts. The lift and the regular tuple
restriction preserve this property (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_regularBulkFibreCoordinate_unbalanced
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → RGPlanarPattern)
    (hi : ∀ j, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p j) : Set HexVertex))
    (y : Fin 3 → ℂ) {ι : Type*} {C : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C)
    (member : ι) (r : ℝ) (sites : ℕ ≃ HexCoord)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2 * d)))
    (hbal : (U.filter fun j => (out j).2 = true).card ≠
      (U.filter fun j => (out j).2 = false).card) :
    lastMode_regularBulkFibreCoordinate Q L M p hi y D member r out sites U = 0 := by
  unfold lastMode_regularBulkFibreCoordinate
  split_ifs with hU
  · let n := U.card - 2
    let hdeg : U.card = n + 2 := by omega
    let e : Fin (n + 2) ≃ U := (finCongr hdeg.symm).trans
      ((finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm)
    let colour j := (out (e j).val).2
    have hcount (c : Bool) : (Finset.univ.filter fun j => colour j = c).card =
        (U.filter fun j => (out j).2 = c).card := by
      apply Finset.card_bij (fun j _ => (e j).val)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(e j).property, (Finset.mem_filter.mp hj).2⟩
      · intro i _ j _ h
        exact e.injective (Subtype.ext h)
      · intro j hj
        have h := Finset.mem_filter.mp hj
        refine ⟨e.symm ⟨j, h.1⟩, ?_, congrArg Subtype.val (e.apply_symm_apply ⟨j, h.1⟩)⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [colour] using h.2⟩
    have hne : (Finset.univ.filter fun j => colour j = true).card ≠
        (Finset.univ.filter fun j => colour j = false).card := by
      rw [hcount, hcount]
      exact hbal
    have hz (pos : Fin (n + 1) → HexCoord ⧸ rgPeriodLattice T.basis)
        (z : (Fin (n + 1) → rgPeriodLattice T.basis) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
        lastMode_movingBulkRowTerm Q L M D member r sites T y n (colour, pos) z = 0 :=
      lastMode_movingBulkRowTerm_unbalanced Q L M D member r sites T y n (colour, pos) z hne
    dsimp only
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_right
    refine (tsum_congr fun z => ?_).trans tsum_zero
    exact hz _ _
  · rfl

/-- Grouped site rows only carry zero-order jet labels. -/
theorem ultravioletGroupedAlternatingRow_eq_zero_of_order_ne_zero
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (τ : Fin 2 → AddChar HexCoord ℂ) {d : ℕ} (b : Fin (2 * d) → Bool)
    (pos : Fin (2 * d) → HexCoord ⧸ Γ) (coeff : Finset (Fin (2 * d)) → ℂ)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → HexCoord ⧸ Γ)
    (hα : jetWordOrder α ≠ 0) :
    finiteVolumeBBFAlternatingRow Γ τ (lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b pos coeff)) n) α x = 0 := by
  have hgroup (σ : Equiv.Perm (Fin (n + 2))) (z : Fin (n + 2) → HexCoord ⧸ Γ) :
      lastMode_ultravioletGroupedSiteRows b pos coeff n (α ∘ σ) z = 0 := by
    have hperm : jetWordOrder (α ∘ σ) = jetWordOrder α :=
      Equiv.sum_comp σ (fun i => (α i).2.order)
    unfold lastMode_ultravioletGroupedSiteRows
    apply Finset.sum_eq_zero
    intro U _
    split_ifs with h
    swap
    · rfl
    apply Finset.sum_eq_zero
    intro w _
    split_ifs with hw
    · exfalso
      apply hα
      rw [← hperm, ← hw.1]
      simp [jetWordOrder, ultravioletWordLabels, JetMultiIndex.order, JetMultiIndex.zero]
    · rfl
  simp [finiteVolumeBBFAlternatingRow, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hgroup]

end TiltedIsing.Impl.Transfer

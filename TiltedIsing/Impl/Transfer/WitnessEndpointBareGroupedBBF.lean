-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareSignedRows
import Mathlib.Tactic

/-! # Ordered quotient words at the marked vertex of the bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem markedWord_sum_fibre
    {O M L E : Type*} [Fintype O] [Fintype M] [DecidableEq L] [AddCommMonoid E] [Module ℂ E]
    (r : ℕ) (word : O ⊕ M → L) (ordinary : O ⊕ M → ℂ) (marked : M → ℂ)
    (K : (Fin (r + 1) → L) → E) :
    (∑ u : Fin (r + 1) → O ⊕ M, ∑ j : Fin (r + 1),
      (∏ i, if i = j then Sum.elim (fun _ => 0) marked (u i) else ordinary (u i)) •
        K (word ∘ u)) =
    ∑ j : Fin (r + 1), ∑ u : Fin r → O ⊕ M, ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
      ((∑ v : M, if word (.inr v) = z then marked v else 0) * ∏ i, ordinary (u i)) •
        K (j.insertNth z (word ∘ u)) := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  let F (v : O ⊕ M) (u : Fin r → O ⊕ M) :=
    let t := @Fin.insertNth r (fun _ => O ⊕ M) j v u
    (∏ i, if i = j then Sum.elim (fun _ => 0) marked (t i)
      else ordinary (t i)) • K (word ∘ t)
  have hf (v : O ⊕ M) (u : Fin r → O ⊕ M) :
      F v u = (Sum.elim (fun _ => 0) marked v * ∏ i, ordinary (u i)) •
        K (j.insertNth (word v) (word ∘ u)) := by
    have hw : word ∘ j.insertNth v u = j.insertNth (word v) (word ∘ u) := by
      funext i
      induction i using j.succAboveCases <;> simp
    dsimp only [F]
    rw [hw, Fin.prod_univ_succAbove _ j]
    simp [Fin.succAbove_ne]
  let e := Fin.insertNthEquiv (fun _ : Fin (r + 1) => O ⊕ M) j
  rw [← e.sum_comp]
  change (∑ a : (O ⊕ M) × (Fin r → O ⊕ M), F a.1 a.2) = _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [hf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, zero_smul,
    Finset.sum_const_zero, zero_add]
  let H (z : L) : E := (∏ i, ordinary (u i)) • K (j.insertNth z (word ∘ u))
  calc
    _ = ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
        ∑ v ∈ Finset.univ.filter (fun v : M => word (.inr v) = z), marked v • H z := by
      let f (v : M) := (marked v * ∏ i, ordinary (u i)) •
        K (j.insertNth (word (.inr v)) (word ∘ u))
      calc
        _ = ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
            ∑ v ∈ Finset.univ.filter (fun v : M => word (.inr v) = z), f v :=
          (Finset.sum_fiberwise_of_maps_to (fun v hv => Finset.mem_image_of_mem _ hv) f).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro v hv
          dsimp only [f, H]
          rw [(Finset.mem_filter.mp hv).2, smul_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      rw [← Finset.sum_smul, Finset.sum_filter, smul_smul]

set_option backward.isDefEq.respectTransparency false in
/-- In the actual compensated shell, each marked BBF vertex is counted once
per ordered quotient word with its full signed fibre coefficient. The empty
word supplies the scalar term. This is the coefficient whose positive-degree
fibres are represented by the anchored rows in
`witnessEndpoint_bareSignedRows_of_anchoredNorm` (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem LastModeMatchedDispersion.bareMarkedLogOrder_hasDerivAt_groupedMarkedBBF_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (ξ : Ξ) (hT : T ∈ D.tori)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n k d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (outQ : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (Y : Algebra k)
    (hY : SpatialKernelColourBalanced outQ Y) (r : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let p := M.infrared.shell.p
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let g := criticalMatchingShell (criticalHalfCutoff M.infrared)
      (adaptedInfraredCutoff M.infrared 0) false
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let a (i : FiniteVolumeBBFGrid Γ) := witnessMovingCompensatingJet
      (sourceFastSetup S.family S.member) (torusFirstStepActualModeMomentum y i.2⁻¹)
    let moment := firstSourceExternalMomentSeries
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member y))
      (witnessSpatialInteraction D β ξ hT cut y c out)
    let U := firstSourceOrdinaryLogCoefficient moment
    (∀ B, Summable (fun j => ‖(monomialBasis n).coord B (U j)‖)) →
    let W := ∑' j, U j
    let W₀ := W - grassmannScalarPart n W • 1
    let V := ExteriorAlgebra.map
      (lastModeSpatialGridMap y (c / rW) (c * rW) out grid p) W₀ +
        bilinearForm d (Matrix.diagonal (a ∘ grid))
    let Qgrid := ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW outQ grid p) Y
    let I := (WitnessBareSiteWords n ⊕ (FiniteVolumeBBFGrid Γ × Q[Γ] × Q[Γ])) ⊕
      WitnessBareSiteWords k
    let word : I → List (JetLeg × Q[Γ]) :=
      Sum.elim (Sum.elim (witnessBareSiteWord out) fun i =>
        [((jetBlackLabel i.1.1, JetMultiIndex.zero), i.2.1),
         ((jetWhiteLabel i.1.1, JetMultiIndex.zero), i.2.2)]) (witnessBareSiteWord outQ)
    let volume : ℂ := Fintype.card Q[Γ]
    let ordinary : I → ℂ := Sum.elim
      (Sum.elim (witnessBareSiteCoefficient y (c / rW) (c * rW) out W₀)
        (fun i => a i.1 / volume * ((i.1.2 i.2.1)⁻¹ * i.1.2 i.2.2))) (fun _ => 0)
    let marked : I → ℂ := Sum.elim (fun _ => 0) (witnessBareSiteCoefficient y rB rW outQ Y)
    let black (x : JetLeg × Q[Γ]) : Bool := decide (x.1.1.val % 2 = 0)
    let field (x : JetLeg × Q[Γ]) := finiteVolumeBBFSiteField Γ τ
      (finiteVolumeBBFGridField Γ grid) x.1.1 x.1.2 x.2
    let e := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
    let idx := e.symm ∘ finiteVolumeBBFSiteLeg Γ
    let pairing := Matrix.of fun l m => finiteVolumeBBFGridPairing Γ τ g (e l) (e m)
    let K (words : Fin (r + 1) → List (JetLeg × Q[Γ])) :=
      let label := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial pairing (firstTreeInputWordFamily words)
        (black ∘ label) (idx ∘ label) (idx ∘ label) (field ∘ label)
    HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (V + t • Qgrid) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ j : Fin (r + 1), ∑ u : Fin r → I,
        ∑ z ∈ Finset.univ.image (witnessBareSiteWord outQ),
          ((∑ v : WitnessBareSiteWords k, if witnessBareSiteWord outQ v = z then
            witnessBareSiteCoefficient y rB rW outQ Y v else 0) *
            ∏ i, ordinary (u i)) • K (j.insertNth z (word ∘ u))) 0 := by
  intro Γ p τ g rB rW a moment U hsum W W₀ V Qgrid I word volume ordinary marked black field e idx pairing K
  have h : HasDerivAt (fun t : ℂ => finiteVolumeBBFGridLogCoefficient
      (finiteVolumeBBFGridCovariance Γ τ grid g) LinearMap.id (V + t • Qgrid) (r + 1))
      (((r + 1).factorial : ℂ)⁻¹ • ∑ u : Fin (r + 1) → I, ∑ j : Fin (r + 1),
        (∏ i, if i = j then marked (u i) else ordinary (u i)) • K (word ∘ u)) 0 :=
    M.bareMarkedLogOrder_hasDerivAt_signedBBF_of_summable S ξ hT cut c out outQ grid Y hY r hsum
  have he := markedWord_sum_fibre r word ordinary (witnessBareSiteCoefficient y rB rW outQ Y) K
  change HasDerivAt _ (((r + 1).factorial : ℂ)⁻¹ •
    ∑ j : Fin (r + 1), ∑ u : Fin r → I,
      ∑ z ∈ Finset.univ.image (word ∘ Sum.inr),
        ((∑ v : WitnessBareSiteWords k, if word (.inr v) = z then
          witnessBareSiteCoefficient y rB rW outQ Y v else 0) *
          ∏ i, ordinary (u i)) • K (j.insertNth z (word ∘ u))) 0
  rw [← he]
  exact h

end TiltedIsing.Impl.Transfer

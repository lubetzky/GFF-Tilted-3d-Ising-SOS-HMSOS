-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLabelWindow
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOrderedHistories
import Mathlib.Tactic

/-! # Reassembling the signed planar label coefficient on its pinned fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical

private theorem labelHistory_hasSum_on_commonWindow
    {T : RGTorusShape} {m d k : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (U : Finset (Fin (2 * d))) (hU : 0 < U.card) (hk : U.card = k)
    (y : Fin 3 → ℂ) (phase result : ℂ)
    (P : (Fin (m + 1) → rgPeriodLattice T.basis) → ∀ w : ℕ, Finset (Fin (2 * w)) → ℂ) :

    (let Γ := rgPeriodLattice T.basis
     let pin : Fin (k) := ⟨0, hk ▸ hU⟩
     let idx := (Fin (m + 1) → Γ) × {δ : Fin (k) → Γ // δ pin = 0}
     let en : Fin (k) ≃ U :=
       (finCongr ((Fintype.card_coe U).trans hk).symm).trans (Fintype.equivFin U).symm
     let v (j : Fin (k)) := (infraredTorusImageEquiv Γ ((out (en j).val).1, 0),
       (out (en j).val).2)
     let word (z : idx) j := torusFirstStepImageOutputOccurrence
       ((v j).1 + (z.2.val j).val, (v j).2)
     let window (z : idx) := firstTreeSupportWindowSize sites (Finset.univ.image (word z))
     let term (g : ∀ z : idx, Fin (k) → Fin (2 * window z)) (z : idx) :=
       let W := Finset.univ.image (g z)
       let sT := (monomialBasis d).coord U
         (ExteriorAlgebra.ιMulti ℂ (k) (fun j => Pi.single (en j).val 1))
       let sW := (monomialBasis (window z)).coord W
         (ExteriorAlgebra.ιMulti ℂ (k) (fun j => Pi.single (g z j) 1))
       let twist := ∏ j, torusFirstStepImageBoundaryCharacter T y (v j).2 (z.2.val j)
       ((∏ j, torusFirstStepImageVertexPhase y (v j))⁻¹ * ((twist * phase) * (sT * sW))) *
         P z.1 (window z) W
     ∃ g : ∀ z : idx, Fin k → Fin (2 * window z),
       (∀ z, Function.Injective (g z)) ∧
       (∀ z j, firstTreeWindowOutput sites (window z) (g z j) = word z j) ∧
       HasSum (term g) result) →
    (let Γ := rgPeriodLattice T.basis
     let pin : Fin (U.card) := ⟨0, hU⟩
     let idx := (Fin (m + 1) → Γ) × {δ : Fin (U.card) → Γ // δ pin = 0}
     let en : Fin (U.card) ≃ U :=
       (finCongr ((Fintype.card_coe U).trans rfl).symm).trans (Fintype.equivFin U).symm
     let v (j : Fin (U.card)) := (infraredTorusImageEquiv Γ ((out (en j).val).1, 0),
       (out (en j).val).2)
     let word (z : idx) j := torusFirstStepImageOutputOccurrence
       ((v j).1 + (z.2.val j).val, (v j).2)
     let window (z : idx) := firstTreeSupportWindowSize sites (Finset.univ.image (word z))
     let term (g : ∀ z : idx, Fin (U.card) → Fin (2 * window z)) (z : idx) :=
       let W := Finset.univ.image (g z)
       let sT := (monomialBasis d).coord U
         (ExteriorAlgebra.ιMulti ℂ (U.card) (fun j => Pi.single (en j).val 1))
       let sW := (monomialBasis (window z)).coord W
         (ExteriorAlgebra.ιMulti ℂ (U.card) (fun j => Pi.single (g z j) 1))
       let twist := ∏ j, torusFirstStepImageBoundaryCharacter T y (v j).2 (z.2.val j)
       ((∏ j, torusFirstStepImageVertexPhase y (v j))⁻¹ * ((twist * phase) * (sT * sW))) *
         P z.1 (window z) W
     ∀ g : ∀ z : idx, Fin U.card → Fin (2 * window z),
       (∀ z j, firstTreeWindowOutput sites (window z) (g z j) = word z j) →
       HasSum (term g) result) := by
  subst k
  intro h Γ pin idx en v word window term g hloc
  obtain ⟨g', _, hloc', hsum⟩ := h
  have h : g' = g := by
    funext z j
    exact firstTreeWindowOutput_injective sites _ ((hloc' z j).trans (hloc z j).symm)
  subst g'
  exact hsum

set_option backward.isDefEq.respectTransparency false in
/-- The regular signed planar chart coefficient is the ordered bulk
coefficient summed on one common absolute-output fibre. Its exterior
coordinate, local phase, and Taylor factorial are explicit
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem LastModeMovingPlanarLabelCoefficient.hasSum_pinnedFibre
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (cert : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {T : RGTorusShape} {m : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (a₁ : ι) (r : ℝ) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (sites : ℕ ≃ HexCoord) (value : Finset (Fin (2 * d)) → ℂ)
    (h : LastModeMovingPlanarLabelCoefficient cert L M p cut y D a₁ r out sites value)
    (hout : Function.Injective out) (hw : D.weights = cut.cutoff.weights)
    (hdet : ∀ j, firstTreeCanonicalInputCoefficient cert D.weights (fun _ => 1) (p j) ≠ 0 →
      (selectedPatchMatrix (firstTreeCanonicalInputData L M (p j)).2.2 D.weights).det ≠ 0)
    (U : Finset (Fin (2 * d))) (hU : 0 < U.card) :
    let Γ := rgPeriodLattice T.basis
    let pin : Fin U.card := ⟨0, hU⟩
    let idx := (Fin (m + 1) → Γ) × {δ : Fin U.card → Γ // δ pin = 0}
    let en : Fin U.card ≃ U :=
      (finCongr (Fintype.card_coe U).symm).trans (Fintype.equivFin U).symm
    let gT (j : Fin U.card) := (en j).val
    let v (j : Fin U.card) := (infraredTorusImageEquiv Γ ((out (gT j)).1, 0), (out (gT j)).2)
    let word (z : idx) j := torusFirstStepImageOutputOccurrence
      ((v j).1 + (z.2.val j).val, (v j).2)
    let twist (z : idx) := ∏ j, torusFirstStepImageBoundaryCharacter T y (v j).2 (z.2.val j)
    let phase := ∏ j, torusFirstStepImageVertexPhase y (v j)
    let sign := (monomialBasis d).coord U
      (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gT j) 1))
    let lift (Z : Fin (m + 1) → Γ) : FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
      ⟨m, fun j => firstBulkInputTranslation (Z j).val (p j)⟩
    HasSum (fun z : idx =>
      (phase⁻¹ * sign) * (twist z *
        (((m + 1).factorial : ℂ) * (initialEndpoint_orderingSign (word z) *
          movingFirstStepSignedGlobalCoefficient cert L M D a₁ r sites (lift z.1)
            (Finset.univ.image (word z)))))) (value U) := by
  intro Γ pin idx en gT v word twist phase sign lift
  let W (z : idx) := firstTreeSupportWindowSize sites (Finset.univ.image (word z))
  have hgT : Function.Injective gT := Subtype.val_injective.comp en.injective
  obtain ⟨g, hg, hloc⟩ := lastMode_movingPlanarLabel_commonWindow out hout gT hgT sites
  let gW (z : idx) : Fin U.card → Fin (2 * W z) := g z.2.val
  have hlocW (z : idx) (j : Fin U.card) :
      firstTreeWindowOutput sites (W z) (gW z j) = word z j := hloc z.2.val j
  let n j := (firstTreeCanonicalInputData L M (p j)).1
  let words := firstTreePatchWord n
  let label := firstTreeInputSlotLabel words
  let colour j := (label j).2
  let Choice := {P : Finset (Fin (Fintype.card (FirstTreeInputSlot words))) //
    firstTreeRoleCount (firstTreeChoiceRole colour P) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour P) .fastBlack}
  let role (P : Choice) := firstTreeChoiceRole colour P.val
  let q (P : Choice) := firstTreeRoleCount (role P) .fastBlack
  let k (P : Choice) := firstTreeRoleCount (role P) .external
  let occ (P : Choice) := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
    (firstTreeBalancedRoleEnum (role P) P.property)
  let trees := wickSpanningTrees (V := Fin (m + 1))
  let hist (P : Choice) (S : Finset (ForestPair (Fin (m + 1)))) :=
    compatibleContractionHistories S.toList (occ P).blackVertex (occ P).whiteVertex
  let rows (P : Choice) := firstTreePatchSlotIndex n ∘ firstTreeRoleBlackSlot (role P) P.property
  let cols (P : Choice) := firstTreePatchSlotIndex n ∘ firstTreeRoleWhiteSlot (role P) P.property
  let slot (P : Choice) := label ∘ firstTreeRoleExternalSlot (role P) P.property
  let patch j := (firstTreeCanonicalInputData L M (p j)).2.2
  let Pterm (P : Choice) (S : Finset (ForestPair (Fin (m + 1))))
      (H : ContractionHistory (q P) S.toList.length)
      (Z : Fin (m + 1) → Γ) (w : ℕ) (J : Finset (Fin (2 * w))) :=
    let Sz j := (patch j).translate (Z j).val
    ∑ f, torusFirstStepBBFCoordinateSummand (occ P)
      ((firstStepFamilyPatchCovariance Sz D a₁).submatrix (rows P) (cols P))
      (fun j => firstStepFamilyPatchConvolutionVector Sz D a₁ r
        (firstTreeWindowSite sites w) (slot P j)) J S H f
  let inputPhase := ∏ j, firstTreeCanonicalWordPhase L M (p j) *
    (firstTreeCanonicalInputCoefficient cert cut.cutoff.weights (fun _ => 1) (p j) /
      (selectedPatchMatrix (patch j) cut.cutoff.weights).det)
  let uW (z : idx) := Finset.univ.image (gW z)
  let sW (z : idx) := (monomialBasis (W z)).coord (uW z)
    (ExteriorAlgebra.ιMulti ℂ U.card (fun j => Pi.single (gW z j) 1))
  let amplitude (P : Choice) (S : Finset (ForestPair (Fin (m + 1))))
      (H : ContractionHistory (q P) S.toList.length) (z : idx) :=
    if U.card = k P then
      (phase⁻¹ * ((twist z * inputPhase) * (sign * sW z))) *
        Pterm P S H z.1 (W z) (uW z)
    else 0
  unfold LastModeMovingPlanarLabelCoefficient at h
  obtain ⟨reference, hsum, hzero, hvalue⟩ := h
  rw [hvalue]
  have hsumAll : HasSum (fun z : idx => ∑ P : Choice, ∑ S ∈ trees, ∑ H ∈ hist P S,
      amplitude P S H z) (∑ P : Choice, ∑ S ∈ trees, ∑ H ∈ hist P S, reference P S H U) := by
    apply hasSum_sum
    intro P _
    apply hasSum_sum
    intro S hS
    apply hasSum_sum
    intro H hH
    by_cases hk : U.card = k P
    · have hpos : 0 < k P := hk ▸ hU
      have hlocal := hsum P S hS H hH U hpos hk
      have hpin := labelHistory_hasSum_on_commonWindow (m := m) out sites U hU hk y inputPhase
        (reference P S H U) (Pterm P S H)
      specialize hpin (by
        obtain ⟨g', hg', hgLoc, hgSum⟩ := hlocal
        refine ⟨g', hg', hgLoc, ?_⟩
        exact hgSum.congr_fun (fun z => by
          dsimp only [Pterm, rows, cols, firstTreePatchSlotIndex, Function.comp_def]
          rfl)) gW hlocW
      simpa only [amplitude, ite_eq_left hk] using hpin
    · rw [hzero P S H U (Or.inr hk)]
      simp only [amplitude, ite_eq_right hk]
      exact hasSum_zero
  refine hsumAll.congr_fun ?_
  intro z
  -- At each lift the finite BBF sum is the ordered global coefficient.
  have hW : Function.Injective (gW z) := hg z.2.val
  have h := lastMode_movingPlanarOrderedCoefficient_eq_histories cert L M D a₁
    ⟨m, p⟩ (fun j => (z.1 j).val) r sites (gW z) hW hdet
  have hword : firstTreeWindowOutput sites (W z) ∘ gW z = word z := funext (hlocW z)
  rw [hword] at h
  let phaseD := ∏ j, firstTreeCanonicalWordPhase L M (p j) *
    (firstTreeCanonicalInputCoefficient cert D.weights (fun _ => 1) (p j) /
      (selectedPatchMatrix (patch j) D.weights).det)
  change ((m + 1).factorial : ℂ) * (initialEndpoint_orderingSign (word z) *
      movingFirstStepSignedGlobalCoefficient cert L M D a₁ r sites (lift z.1)
        (Finset.univ.image (word z))) =
    phaseD * sW z * ∑ P : Choice, if k P = U.card then
      ∑ S ∈ trees, ∑ H ∈ hist P S, Pterm P S H z.1 (W z) (uW z)
    else 0 at h
  have hinput : phaseD = inputPhase := by
    dsimp only [phaseD, inputPhase]
    rw [hw]
  rw [h, hinput]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro P _
  by_cases hk : U.card = k P
  · have hk' : k P = U.card := hk.symm
    simp only [amplitude, ite_eq_left hk, ite_eq_left hk', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro H _
    ac_rfl
  · have hk' : k P ≠ U.card := Ne.symm hk
    simp only [amplitude, ite_eq_right hk, ite_eq_right hk', Finset.sum_const_zero, mul_zero]

end TiltedIsing.Impl.Transfer

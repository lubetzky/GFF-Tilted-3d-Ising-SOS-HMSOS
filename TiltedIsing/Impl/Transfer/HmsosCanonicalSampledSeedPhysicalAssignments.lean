-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPhysicalPrincipal
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedPlanarHistorySum

/-! # Matching all exterior assignments of one physical ultraviolet history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann MeasureTheory
open scoped Classical

/-- A balanced history with the wrong exterior degree has an empty assignment sum. -/
theorem hmsosSampledUVBBFHistoryEntry_eq_zero_of_externalDegree_ne
    {V : Type*} [Fintype V] [LinearOrder V] {N m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin n → Fin (2 * d))
    (h : HmsosSampledUVBBFHistoryIndex a colour)
    (hne : firstTreeRoleCount (firstTreeChoiceRole colour h.1.val) .external ≠ n) :
    hmsosSampledUVBBFHistoryEntry C a colour b w e v h = 0 := by
  have hempty : IsEmpty (Fin (firstTreeRoleCount (firstTreeChoiceRole colour h.1.val) .external) ≃ Fin n) :=
    ⟨fun σ => hne (by simpa only [Fintype.card_fin] using Fintype.card_congr σ)⟩
  simp [hmsosSampledUVBBFHistoryEntry]

/-- A bijection of the external slots with the output enumeration covers
the entire output support. Thus the history sum can read each coordinate
on the image of its own assignment. -/
theorem hmsosSampledUVBBFHistoryEntry_eq_sum_coordinateAssignments
    {V : Type*} [Fintype V] [LinearOrder V] {N m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (colour : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (v : Fin n → Fin (2 * d))
    (h : HmsosSampledUVBBFHistoryIndex a colour) :
    let role := firstTreeChoiceRole colour h.1.val
    let balance := h.1.property
    let f := firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum role balance)
    let C' := C.submatrix (b ∘ firstTreeRoleBlackSlot role balance)
      (w ∘ firstTreeRoleWhiteSlot role balance)
    let external := e ∘ firstTreeRoleExternalSlot role balance
    hmsosSampledUVBBFHistoryEntry C a colour b w e v h =
      ∑ σ : Fin (firstTreeRoleCount role .external) ≃ Fin n,
        torusFirstStepBBFCoordinateSummand f C' external
          (Finset.univ.image (v ∘ σ)) h.2.1.val h.2.2.val (v ∘ σ) := by
  intro role balance f C' external
  unfold hmsosSampledUVBBFHistoryEntry
  apply Finset.sum_congr rfl
  intro σ _
  have hx : Finset.univ.image (v ∘ σ) = Finset.univ.image v := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective σ.surjective]
  rw [hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The signed physical principal history, summed over its exterior assignments.
The retained degree identifies those assignments with permutations of the BBF
external slots (Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPhysicalPrincipalHistory_sum_eq_of_externalDegree
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement fast z x‖))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
    (P : Finset (Fin (Fintype.card (FirstTreeInputSlot
      (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1))))))
    (hb : firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack)
    (a : GaussianOccurrenceFamily (Fin (r + 1))
      (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack +
       firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external))
    (S : Finset (ForestPair (Fin (r + 1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .fastBlack) S.toList.length)
    {m : ℕ} (o : Fin (m + 2) → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (δ : Fin (m + 2) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (dW : ℕ) (gen : Fin (m + 2) → Fin (2 * dW))
    (hgen : Function.Injective gen)
    (hk : ∀ i, firstTreeWindowOutput sites dW (gen i) =
      firstTreePlanarOccurrence ((o i).1 + (δ i).val, !(o i).2))
    (he : (firstTreeRoleCount (firstTreeChoiceRole
        (fun j => (firstTreeInputSlotLabel
          (firstTreePatchWord (fun v => (firstTreeCanonicalInputData L M (p v)).1)) j).2) P)
          .external) = m + 2)
    (Z : Fin (r + 1) → rgPeriodLattice T.basis) (rExt : ℝ) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let colour j := (label j).2
    let role := firstTreeChoiceRole colour P
    let q := firstTreeRoleCount role .fastBlack
    let e := firstTreeRoleCount role .external
    let row (i : Fin q) := idx (firstTreeRoleBlackSlot role hb i)
    let col (j : Fin q) := idx (firstTreeRoleWhiteSlot role hb j)
    let slot (i : Fin e) := label (firstTreeRoleExternalSlot role hb i)
    let rows i := firstTreePatchEnum n (row i)
    let cols j := firstTreePatchEnum n (col j)
    let C v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let lift v := Z v - δ 0
    let entry : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ b, C (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((patch (cols j).1).black b + (lift (cols j).1).val)
        ((patch (rows i).1).white (rows i).2 + (lift (rows i).1).val) 0
    let exterior (σ : Fin e ≃ Fin (m + 2)) := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
      (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
      (fun v => (patch v).black) (fun v => (patch v).white)
      (slot j) (o (σ j)).2 (o (σ j)).1 (lift (slot j).1.1) (δ (σ j) - δ 0)
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
    let out := torusFirstStepImageSiteEquiv T
    let v := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let factor (σ : Fin e ≃ Fin (m + 2)) := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (v ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ _ (fun j => Pi.single (v (σ j)) 1))
    let X := Finset.univ.image (fun j => torusFirstStepImageOutputOccurrence
      ((o j).1 + (δ j).val, (o j).2))
    let Sz v := (patch v).translate (Z v).val
    let Cw := (firstStepFamilyPatchCovariance Sz D member).submatrix row col
    let external := firstStepFamilyPatchConvolutionVector Sz D member 1 (firstTreeWindowSite sites dW)
    let sign := initialEndpoint_orderingSign
      (initialEndpoint_windowTuple sites dW (Finset.univ.image gen))
    hmsosSampledUVPlanarProjectionPhase out y rExt X *
        (sign * prefactors.plane * ∑ σ : Fin e ≃ Fin (m + 2),
          torusFirstStepBBFCoordinateSummand a Cw (fun j => external (slot j))
            (Finset.univ.image (gen ∘ σ)) S h (fun j => gen (σ j))) =
      prefactors.torus * ∑ σ : Equiv.Perm (Fin e),
        factor (σ.trans (finCongr he)) *
          (contractionCovarianceProduct entry h * exterior (σ.trans (finCongr he))) * residual := by
  intro n patch words label idx colour role q e row col slot rows cols C lift entry exterior
    residual out v factor X Sz Cw external sign
  simp only [Finset.mul_sum]
  let eqv : Equiv.Perm (Fin e) ≃ (Fin e ≃ Fin (m + 2)) :=
    Equiv.equivCongr (Equiv.refl _) (finCongr he)
  apply (Fintype.sum_equiv eqv.symm _ _ ?_)
  intro σ
  have hσ : (eqv.symm σ).trans (finCongr he) = σ := by
    apply Equiv.ext
    intro j
    simp [eqv]
  rw [hσ]
  have hp := hmsosSampledUVPhysicalPrincipalHistory_eq_of_matchedKernel F T hT L M cut hprofile
    fast z hs y hy₀ hy₁ hy₂ D member hw hd hkernel hm p hi hsmall prefactors P hb a S h
    o ho δ sites dW gen hgen hk σ Z rExt
  simpa only [factor, mul_assoc] using hp

set_option backward.isDefEq.respectTransparency false in
/-- A grouped planar BBF history at the window of its absolute output
support equals the matched principal history at the same degree.
The window ordering sign is the physical support sign. Histories of a
different exterior degree give zero.
Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVPhysicalBBFHistoryEntry_eq_of_externalDegree
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (cut : TorusFirstStepCutoff) (hprofile : cut.profile = firstParametersProfile)
    (fast : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter fast.toSmall.s₀.val fast.toSmall.bStar)
    (hs : Summable (fun x => ‖dressedSourceFastSpatialMatrixElement fast z x‖))
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {ι : Type} {Cf : FirstStepFamilyConstants} (D : FirstStepFamilyData ι Cf) (member : ι)
    (hw : D.weights = cut.cutoff.weights) (hd : Cf.scale = cut.cutoff.d.val)
    (hkernel : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement fast z x)
    (hm : ∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.val) k)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (prefactors : HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M p y))
    {m : ℕ} (o : Fin (m + 2) → HexVertex)
    (ho : Function.Injective (quotientHex (rgPeriodLattice T.basis) ∘ o))
    (δ : Fin (m + 2) → rgPeriodLattice T.basis)
    (sites : ℕ ≃ HexCoord) (Z : Fin (r + 1) → rgPeriodLattice T.basis) (rExt : ℝ) :
    let word j := torusFirstStepImageOutputOccurrence ((o j).1 + (δ j).val, (o j).2)
    let X := Finset.univ.image word
    let dW := firstTreeSupportWindowSize sites X
    ∀ (gen : Fin (m + 2) → Fin (2 * dW)),
      Function.Injective gen →
      (∀ j, firstTreeWindowOutput sites dW (gen j) = word j) →
      Finset.univ.image gen = firstTreeWindowLabels sites dW X →
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let patch v := (firstTreeCanonicalInputData L M (p v)).2.2
    let words := firstTreePatchWord n
    let label := firstTreeInputSlotLabel words
    let idx := firstTreePatchSlotIndex n
    let colour j := (label j).2
    let wordsFamily := firstTreeInputWordFamily words
    ∀ (hist : HmsosSampledUVBBFHistoryIndex wordsFamily colour),
    let P := hist.1.val
    let hb := hist.1.property
    let S := hist.2.1.val
    let h := hist.2.2.val
    let role := firstTreeChoiceRole colour P
    let q := firstTreeRoleCount role .fastBlack
    let e := firstTreeRoleCount role .external
    let a := firstTreeOccurrenceRelabel wordsFamily (firstTreeBalancedRoleEnum role hb)
    let row (i : Fin q) := idx (firstTreeRoleBlackSlot role hb i)
    let col (j : Fin q) := idx (firstTreeRoleWhiteSlot role hb j)
    let slot (i : Fin e) := label (firstTreeRoleExternalSlot role hb i)
    let rows i := firstTreePatchEnum n (row i)
    let cols j := firstTreePatchEnum n (col j)
    let C v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T cut.cutoff.weights y)
    let lift v := Z v - δ 0
    let entry : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      ∑ b, C (cols j).1 b (cols j).2 * lastMode_movingFastPairImage T fast z y
        ((patch (cols j).1).black b + (lift (cols j).1).val)
        ((patch (rows i).1).white (rows i).2 + (lift (rows i).1).val) 0
    let exterior (σ : Fin e ≃ Fin (m + 2)) := ∏ j, lastModeUltravioletLiftedExternalEntry C cut y
      (rExt / Real.sqrt cut.cutoff.d.val) (rExt * Real.sqrt cut.cutoff.d.val)
      (fun v => (patch v).black) (fun v => (patch v).white)
      (slot j) (o (σ j)).2 (o (σ j)).1 (lift (slot j).1.1) (δ (σ j) - δ 0)
    let residual := ∫ s in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex entry s h).det
    let out := torusFirstStepImageSiteEquiv T
    let v := out.symm ∘ quotientHex (rgPeriodLattice T.basis) ∘ o
    let factor (σ : Fin e ≃ Fin (m + 2)) := (a.wickSign * (contractionHistorySign h : ℂ)) *
      (monomialBasis (torusFirstStepSiteCount T)).coord (Finset.univ.image (v ∘ σ))
        (ExteriorAlgebra.ιMulti ℂ e (fun j => Pi.single (v (σ j)) 1))
    let Sz v := (patch v).translate (Z v).val
    let Cw := firstStepFamilyPatchCovariance Sz D member
    let external := firstStepFamilyPatchConvolutionVector Sz D member 1 (firstTreeWindowSite sites dW)
    hmsosSampledUVPlanarProjectionPhase out y rExt X *
        (initialEndpoint_supportSign sites X * prefactors.plane *
          hmsosSampledUVBBFHistoryEntry Cw wordsFamily colour idx idx (external ∘ label) gen hist) =
      if he : e = m + 2 then
        prefactors.torus * ∑ σ : Equiv.Perm (Fin e),
          factor (σ.trans (finCongr he)) *
            (contractionCovarianceProduct entry h * exterior (σ.trans (finCongr he))) * residual
      else 0 := by
  intro word X dW gen hgen hk hlabels n patch words label idx colour wordsFamily hist
    P hb S h role q e a row col slot rows cols C lift entry exterior residual out v factor Sz Cw external
  have hsign :
      initialEndpoint_supportSign sites X =
        initialEndpoint_orderingSign (initialEndpoint_windowTuple sites dW (Finset.univ.image gen)) :=
    initialEndpoint_supportSign_of_windowLabels sites word gen hlabels
  by_cases he : e = m + 2
  · rw [dite_eq_left he, hsign, hmsosSampledUVBBFHistoryEntry_eq_sum_coordinateAssignments]
    exact hmsosSampledUVPhysicalPrincipalHistory_sum_eq_of_externalDegree
      F T hT L M cut hprofile fast z hs y hy₀ hy₁ hy₂ D member hw hd hkernel hm p hi hsmall
      prefactors P hb a S h o ho δ sites dW gen hgen hk he Z rExt
  · rw [dite_eq_right he, hmsosSampledUVBBFHistoryEntry_eq_zero_of_externalDegree_ne
      Cw wordsFamily colour idx idx (external ∘ label) gen hist he, mul_zero, mul_zero]

end TiltedIsing.Impl.Transfer

end

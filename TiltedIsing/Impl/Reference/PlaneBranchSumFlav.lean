-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSumShell
import Mathlib.Tactic

/-! # The pre-trim identity without the flavour neutrality of the output word

Step (b4-datum), flavour charge conservation, piece 7.  The output word `α` of the identities
`hasSum_branch_labels_of_neutral_or_zero`, `hasSum_branch_labels_pairs`,
`hasSum_branch_labels_self`, `hasSum_branch_labels_branching` was required to be flavour neutral.
For a non-neutral output word both sides vanish: every plane term vanishes (the colours of the
retained subset are neutral, so no permutation of the output matches them, or they are not neutral
and the plane rows vanish by charge conservation, `NativePositionRetainedSubset.planeHistoryRowSum_eq_zero_of_not_neutral`),
and every lattice symbol vanishes because the contraction of a flavour neutral kernel is flavour
neutral (`JetKernel.oneStepColorContraction_referenceFlavorNeutral`).  The new premise
`hVflav : V.ReferenceFlavorNeutral` is the flavour balance of the input kernel, supplied for the
reference recursion by the `coefficientRgComplexReferenceFlavorNeutral`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The output term of neutral plane colours vanishes at a non-neutral output word. -/
theorem planeOutputTerm_eq_zero_of_not_neutral (D : AdaptedInfraredCutoffData) {N : ℕ}
    (col : Fin N → Bool × Bool) (hcol : PlaneFlavourNeutral D col)
    (rows : VectorMeasure ((Fin N ⊕ Fin 0) → ℝ × ℝ) ℂ) (dirs : Fin N → List (Fin 2))
    (α : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0) :
    planeOutputTerm D col rows dirs α u = 0 := by
  unfold planeOutputTerm
  refine Finset.sum_eq_zero fun π _ => ?_
  have hmis : ¬ ∀ x, planeColourOfLabel D (α (π x)) = col x := by
    intro h
    apply hα
    have h1 : ∀ x, labelOfColour D (col x) = α (π x) := fun x => by
      rw [← h x, labelOfColour_planeColourOfLabel]
    have h2 : ∑ x, referenceFlavorCharge (α (π x)) = ∑ k, referenceFlavorCharge (α k) :=
      Equiv.sum_comp π (fun k => referenceFlavorCharge (α k))
    rw [← h2]
    have h3 : PlaneFlavourNeutral D col := hcol
    unfold PlaneFlavourNeutral at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun x _ => by rw [h1 x]
  have : planeColourLeaf (r := 0) (f := fun _ => N) (v := 0) D col rows dirs (fun x => α (π x))
      (fun x => u (π x)) = 0 := by
    unfold planeColourLeaf
    rw [if_neg hmis]
  rw [this, mul_zero]

/-- The plane term of a retained subset vanishes at a non-neutral output word, for flavour neutral
incoming blocks (given the finite mass of the placed history densities). -/
theorem planeTerm_eq_zero_of_not_neutral_output (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) {r : ℕ} (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ}
    (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (Ub v).variation]
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (hblocks : ∀ v, PlaneFlavourNeutral D (colb v))
    (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0)
    (hint : K.degree = m + 2 → PlaneHistoryMass (src := fun _ => 0) D g j K root dirb Ub factor) :
    planeTerm D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTerm
  split_ifs with hdeg
  · by_cases hK : PlaneFlavourNeutral D K.colors
    · rw [planeOutputTerm_eq_zero_of_not_neutral D K.colors hK _ _ _ _ ?_]
      · simp
      · intro h
        apply hα
        rw [← h]
        exact (Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)).symm
    · rw [K.planeHistoryRowSum_eq_zero_of_not_neutral D g j hz hblocks hK root dirb (noSource r)
        (.inl ⟨0, K.degree_pos⟩) Ub factor (hint hdeg), planeOutputTerm_zero]
      simp
  · rfl

/-- The symbol of a canonical colour contraction of a flavour neutral kernel vanishes at a
non-neutral output word. -/
theorem oneStepColorContraction_symbol_eq_zero_of_not_neutral (D : AdaptedInfraredCutoffData)
    (F : Fin 2 → ℝ × ℝ → ℂ) {r : ℕ} (d : JetKernelOneStepColorDatum r) (V : JetKernel D.shell.p)
    (hV : V.ReferenceFlavorNeutral) {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0) :
    (JetKernel.oneStepColorContraction (sourceRGShellPairing D F) r d (fun _ => V)).symbol
      (m + 1) α u = 0 :=
  (JetKernel.oneStepColorContraction_referenceFlavorNeutral D F d _ (fun _ => hV)).symbol_eq_zero
    α u hα

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The plane terms of all retained subsets of a tuple of incoming labels vanish at a non-neutral
output word, when every block is flavour neutral or has the zero coefficient. -/
theorem planeTerm_eq_zero_of_not_neutral_output_labels
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation] {r m : ℕ}
    (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (hα : ∑ k, referenceFlavorCharge (α k) ≠ 0)
    (gc : ℂ) (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (c : ℕ → ℂ) (root : Fin (r + 1)) (factor : ℂ)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (r + 1) → I) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)) ∨ U (ℓ v) = 0)
    (ℓ : Fin (r + 1) → I)
    (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v))) :
    planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
      (fun v => dirs (ℓ v)) α u root factor K = 0 := by
  by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
  · exact planeTerm_eq_zero_of_not_neutral_output (packet7C3SelectedChart B i) gc j hzn c
      (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K hall hα
      (fun hdeg => hint ℓ hall K hdeg)
  · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
    exact planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) gc j c
      (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K v₀
      ((hflav ℓ v₀).resolve_left hv₀)

/-- The pre-trim identity of one branching order without the flavour neutrality of the output word:
`hasSum_branch_labels_of_neutral_or_zero` with `hneut` removed and the flavour balance `hVflav` of
the input kernel added (both sides vanish at a non-neutral output word).
PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hVflav` and the hypotheses of
`hasSum_branch_labels_of_neutral_or_zero`. -/
theorem hasSum_branch_labels_flav (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {r m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (r + 1) → I) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)) ∨ U (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) := by
  by_cases hneut : ∑ k, referenceFlavorCharge (α k) = 0
  · exact hasSum_branch_labels_of_neutral_or_zero B i z j deg col dirs U hz hdeg2 hdeven V S hκ0 hρ
      hV hExact c hInv hsize α u huA hcons hneut gc hzj hzn root factor hfactor hint hflav hsumP g
      hg
  · subst hg
    have hlat := fun Dd : JetKernelOneStepColorDatum (r + 1) =>
      oneStepColorContraction_symbol_eq_zero_of_not_neutral (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true j) Dd V hVflav α u hneut
    have hpl := planeTerm_eq_zero_of_not_neutral_output_labels B i j deg col dirs U α u hneut gc hzn
      c root factor hint hflav
    simp only [hlat, hpl, Finset.sum_const_zero, tsum_zero]
    exact hasSum_zero

/-- The pre-trim identity restricted by the number of contracted pairs, without the flavour
neutrality of the output word: `hasSum_branch_labels_pairs` with `hneut` removed and the flavour
balance `hVflav` of the input kernel added.  PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`,
`hVflav` and the hypotheses of `hasSum_branch_labels_pairs`. -/
theorem hasSum_branch_labels_pairs_flav (Q : ℕ → Prop) [DecidablePred Q] (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {r m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (r + 1) → I) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)) ∨ U (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if Q K.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖
        else 0))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          if Q K.pairs then
            planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
              (fun v => dirs (ℓ v)) α u root factor K
          else 0)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        if Q Dd.pairs then
          (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u
        else 0) := by
  by_cases hneut : ∑ k, referenceFlavorCharge (α k) = 0
  · exact hasSum_branch_labels_pairs B i z j deg col dirs U Q hz hdeg2 hdeven V S hκ0 hρ hV hExact c
      hInv hsize α u huA hcons hneut gc hzj hzn root factor hfactor hint hflav hsumP g hg
  · subst hg
    have hlat := fun Dd : JetKernelOneStepColorDatum (r + 1) =>
      oneStepColorContraction_symbol_eq_zero_of_not_neutral (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true j) Dd V hVflav α u hneut
    have hpl := planeTerm_eq_zero_of_not_neutral_output_labels B i j deg col dirs U α u hneut gc hzn
      c root factor hint hflav
    simp only [hlat, hpl, Finset.sum_const_zero, tsum_zero, ite_self]
    exact hasSum_zero

/-- The contracted part of the pre-trim identity for a single incoming block, without the flavour
neutrality of the output word (`hasSum_branch_labels_self` with `hneut` removed and `hVflav`
added).  PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hVflav` and the hypotheses of
`hasSum_branch_labels_self`. -/
theorem hasSum_branch_labels_self_flav (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (0 + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (0 + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (0 + 1) → I) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)) ∨ U (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : Fin (0 + 1) → I =>
      ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
          0 < K.pairs},
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (0 + 1) → I =>
        ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
            0 < K.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val)
      (∑' a : JetKernelOneStepCanonicalSelfIndex,
        (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u) := by
  have hsumP' : Summable (fun ℓ : Fin (0 + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if 0 < K.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖
        else 0) := by
    refine hsumP.congr fun ℓ => ?_
    exact (sum_ite_eq_sum_subtype (fun K : NativePositionRetainedSubset (fun v => deg (ℓ v))
      (fun v => col (ℓ v)) => 0 < K.pairs) (fun K => ‖planeTerm (packet7C3SelectedChart B i) gc j c
        (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖)).symm
  have hts : ∑' a : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u =
      ∑' Dd : JetKernelOneStepColorDatum (0 + 1),
        if 0 < Dd.pairs then
          (JetKernel.oneStepColorContraction g (0 + 1) Dd (fun _ => V)).symbol (m + 1) α u
        else 0 := by
    rw [tsum_ite_eq_tsum_subtype (fun Dd : JetKernelOneStepColorDatum (0 + 1) => 0 < Dd.pairs)
      (fun Dd => (JetKernel.oneStepColorContraction g (0 + 1) Dd (fun _ => V)).symbol (m + 1) α u)]
    exact selfIndexEquiv.tsum_eq (fun d : JetKernelOneStepSelfColorDatum =>
      (JetKernel.oneStepColorContraction g (0 + 1) d.val (fun _ => V)).symbol (m + 1) α u)
  have hlhs : ∀ ℓ : Fin (0 + 1) → I,
      ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
            0 < K.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val =
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if 0 < K.pairs then
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K
        else 0 := fun ℓ =>
    (sum_ite_eq_sum_subtype (fun K : NativePositionRetainedSubset (fun v => deg (ℓ v))
      (fun v => col (ℓ v)) => 0 < K.pairs) (fun K => planeTerm (packet7C3SelectedChart B i) gc j c
        (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K)).symm
  have h := hasSum_branch_labels_pairs_flav (r := 0) (m := m) B i z j deg col dirs U (fun p => 0 < p) hz
    hdeg2 hdeven V S hκ0 hρ hV hExact hVflav c hInv hsize α u huA hcons gc hzj hzn root factor
    hfactor hint hflav hsumP' g hg
  rw [hts]
  simpa only [hlhs] using h

/-- The contracted part of the pre-trim identity for at least two incoming blocks, without the
flavour neutrality of the output word (`hasSum_branch_labels_branching` with `hneut` removed and
`hVflav` added).  PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hVflav` and the hypotheses of
`hasSum_branch_labels_branching`. -/
theorem hasSum_branch_labels_branching_flav {r : ℕ} (hr : 1 ≤ r) (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
          (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
          (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
          (fun v => dirs (ℓ v)) H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ (ℓ : Fin (r + 1) → I) v,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v)) ∨ U (ℓ v) = 0)
    (hsumP : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
          0 < K.pairs},
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
            0 < K.pairs},
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) := by
  have hzero : ∀ (ℓ : Fin (r + 1) → I)
      (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v))),
      ¬ 0 < K.pairs → planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K = 0 := fun ℓ K hK =>
    K.planeTerm_eq_zero_of_pairs_eq_zero (packet7C3SelectedChart B i) gc j hr c _ _ _ α u root
      factor (Nat.eq_zero_of_not_pos hK)
  have hsub : ∀ (ℓ : Fin (r + 1) → I) (F : NativePositionRetainedSubset (fun v => deg (ℓ v))
      (fun v => col (ℓ v)) → ℝ), (∀ K, ¬ 0 < K.pairs → F K = 0) →
      ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
          0 < K.pairs}, F K.val = ∑ K, F K := fun ℓ F hF => by
    rw [← sum_ite_eq_sum_subtype]
    exact Finset.sum_congr rfl fun K _ => by
      by_cases hK : 0 < K.pairs
      · simp [hK]
      · simp [hK, hF K hK]
  have hsumP' : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K‖) := by
    refine hsumP.congr fun ℓ => ?_
    exact hsub ℓ (fun K => ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
      (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖)
      (fun K hK => by rw [hzero ℓ K hK, norm_zero])
  have h := hasSum_branch_labels_flav B i z j deg col dirs U hz hdeg2 hdeven V S hκ0
    hρ hV hExact hVflav c hInv hsize α u huA hcons gc hzj hzn root factor hfactor
    hint hflav hsumP' g hg
  convert h using 1
  funext ℓ
  have := sum_ite_eq_sum_subtype (fun K : NativePositionRetainedSubset (fun v => deg (ℓ v))
    (fun v => col (ℓ v)) => 0 < K.pairs) (fun K => planeTerm (packet7C3SelectedChart B i) gc j c
      (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K)
  rw [← this]
  exact Finset.sum_congr rfl fun K _ => by
    by_cases hK : 0 < K.pairs
    · simp [hK]
    · simp [hK, hzero ℓ K hK]

end Labels

end TiltedIsing.Impl.Reference.Packet7R1

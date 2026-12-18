-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedBranchSum
public import TiltedIsing.Impl.Reference.PlaneWickSum
import Mathlib.Tactic

/-! # The signed ordinary symbol summed over all arities at a prescribed ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

section

variable {r t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- The summed plane history row vanishes if there are no contracted pairs and at least two
vertices. -/
theorem planeHistoryRowSumAtRatio_eq_zero_of_pairs_zero {q : ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) (factor : ℂ)
    (hq : q = 0) (hr : 1 ≤ r) :
    planeHistoryRowSumAtRatio D g j A pick root χ ψ dirs keepSource anchor U factor = 0 := by
  subst hq
  have := jetKernelOneStepWickHistories_isEmpty_of_pairs_zero hr A.blackVertex A.whiteVertex
  unfold planeHistoryRowSumAtRatio
  exact Finset.sum_of_isEmpty _

end

/-- The plane term of a retained subset without contracted pairs vanishes among at least two
blocks. -/
theorem NativePositionRetainedSubset.planeTermAtRatio_eq_zero_of_pairs_eq_zero
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r : ℕ} (hr : 1 ≤ r)
    (cc : ℕ → ℂ) {fb : Fin (r + 1) → ℕ} (colb : ∀ v, Fin (fb v) → Bool × Bool)
    (Ub : ∀ v, VectorMeasure ((Fin (fb v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirb : ∀ v, Fin (fb v) → List (Fin 2)) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) (root : Fin (r + 1)) (factor : ℂ)
    (K : NativePositionRetainedSubset fb colb) (hK : K.pairs = 0) :
    planeTermAtRatio D g j cc colb Ub dirb α u root factor K = 0 := by
  unfold planeTermAtRatio
  split_ifs with hdeg
  · rw [planeHistoryRowSumAtRatio_eq_zero_of_pairs_zero D g j K.occurrences K.pick root _ _ _ _ _ Ub
      factor hK hr, planeOutputTerm_zero]
    simp
  · rfl

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

theorem hasSum_branch_labels_pairs_flav_atRatio (Q : ℕ → Prop) [DecidablePred Q] (hz : ‖z j‖ < 1)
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
    (hzn : ‖z j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio (packet7C3SelectedChart B i) (z j) j K.occurrences K.pick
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
          ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖
        else 0))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          if Q K.pairs then
            planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
              (fun v => dirs (ℓ v)) α u root factor K
          else 0)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        if Q Dd.pairs then
          (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u
        else 0) := by
  by_cases hneut : ∑ k, referenceFlavorCharge (α k) = 0
  · exact hasSum_branch_labels_pairs_atRatio B i z j deg col dirs U Q hz hdeg2 hdeven V S hκ0 hρ hV hExact c
      hInv hsize α u huA hcons hneut hzn root factor hfactor hint hflav hsumP g hg
  · subst hg
    have hlat := fun Dd : JetKernelOneStepColorDatum (r + 1) =>
      oneStepColorContraction_symbol_eq_zero_of_not_neutral (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true j) Dd V hVflav α u hneut
    have hpl (ℓ : Fin (r + 1) → I)
        (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v))) :
        planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v))
          (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K = 0 := by
      by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
      · exact planeTermAtRatio_eq_zero_of_not_neutral_output (packet7C3SelectedChart B i)
          (z j) j hzn c _ _ _ α u root factor K hall hneut (fun hdeg => hint ℓ hall K hdeg)
      · obtain ⟨v, hv⟩ := not_forall.mp hall
        exact planeTermAtRatio_eq_zero_of_exists_zero (packet7C3SelectedChart B i)
          (z j) j c _ _ _ α u root factor K v ((hflav ℓ v).resolve_left hv)
    simp only [hlat, hpl, Finset.sum_const_zero, tsum_zero, ite_self]
    exact hasSum_zero

/-- The contracted part of the pre-trim identity for a single incoming block, without the flavour
neutrality of the output word (`hasSum_branch_labels_self` with `hneut` removed and `hVflav`
added).  PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hVflav` and the hypotheses of
`hasSum_branch_labels_self`. -/
theorem hasSum_branch_labels_self_flav_atRatio (hz : ‖z j‖ < 1)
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
    (hzn : ‖z j‖ ≤ 1 / 2)
    (root : Fin (0 + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (0 + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio (packet7C3SelectedChart B i) (z j) j K.occurrences K.pick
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
        ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (0 + 1) → I =>
        ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
            0 < K.pairs},
          planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val)
      (∑' a : JetKernelOneStepCanonicalSelfIndex,
        (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u) := by
  have hsumP' : Summable (fun ℓ : Fin (0 + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if 0 < K.pairs then
          ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖
        else 0) := by
    refine hsumP.congr fun ℓ => ?_
    exact (sum_ite_eq_sum_subtype (fun K : NativePositionRetainedSubset (fun v => deg (ℓ v))
      (fun v => col (ℓ v)) => 0 < K.pairs) (fun K => ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c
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
          planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val =
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if 0 < K.pairs then
          planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K
        else 0 := fun ℓ =>
    (sum_ite_eq_sum_subtype (fun K : NativePositionRetainedSubset (fun v => deg (ℓ v))
      (fun v => col (ℓ v)) => 0 < K.pairs) (fun K => planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c
        (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K)).symm
  have h := hasSum_branch_labels_pairs_flav_atRatio (r := 0) (m := m) B i z j deg col dirs U (fun p => 0 < p) hz
    hdeg2 hdeven V S hκ0 hρ hV hExact hVflav c hInv hsize α u huA hcons hzn root factor
    hfactor hint hflav hsumP' g hg
  rw [hts]
  simpa only [hlhs] using h

/-- The contracted part of the pre-trim identity for at least two incoming blocks, without the
flavour neutrality of the output word (`hasSum_branch_labels_branching` with `hneut` removed and
`hVflav` added).  PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, `hVflav` and the hypotheses of
`hasSum_branch_labels_branching`. -/
theorem hasSum_branch_labels_branching_flav_atRatio {r : ℕ} (hr : 1 ≤ r) (hz : ‖z j‖ < 1)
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
    (hzn : ‖z j‖ ≤ 1 / 2)
    (root : Fin (r + 1)) (factor : ℂ) (hfactor : factor ≠ 0)
    (hint : ∀ ℓ : Fin (r + 1) → I,
      (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
      ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
      K.degree = m + 2 →
      ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAtRatio (packet7C3SelectedChart B i) (z j) j K.occurrences K.pick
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
        ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K.val‖))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun ℓ : Fin (r + 1) → I =>
        ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
            0 < K.pairs},
          planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K.val)
      (∑' Dd : JetKernelOneStepColorDatum (r + 1),
        (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) := by
  have hzero (ℓ : Fin (r + 1) → I)
      (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)))
      (hK : ¬ 0 < K.pairs) :
      planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K = 0 :=
    K.planeTermAtRatio_eq_zero_of_pairs_eq_zero _ _ _ hr c _ _ _ α u root factor
      (Nat.eq_zero_of_not_pos hK)
  have hsub {E : Type} [AddCommMonoid E] (ℓ : Fin (r + 1) → I)
      (F : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) → E)
      (hF : ∀ K, ¬ 0 < K.pairs → F K = 0) :
      ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v))
        (fun v => col (ℓ v)) // 0 < K.pairs}, F K.val = ∑ K, F K := by
    rw [← sum_ite_eq_sum_subtype]
    exact Finset.sum_congr rfl fun K _ => by
      by_cases hK : 0 < K.pairs
      · simp [hK]
      · simp [hK, hF K hK]
  have hsumP' : Summable (fun ℓ : Fin (r + 1) → I =>
      ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v))
            (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖) :=
    hsumP.congr fun ℓ => hsub (E := ℝ) ℓ
      (fun K => ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖)
      (fun K hK => by rw [hzero ℓ K hK, norm_zero])
  have h := hasSum_branch_labels_pairs_flav_atRatio B i z j deg col dirs U (fun _ => True)
    hz hdeg2 hdeven V S hκ0 hρ hV hExact hVflav c hInv hsize α u huA hcons hzn root factor
    hfactor hint hflav (by simpa only [ite_true] using hsumP') g hg
  simp only [ite_true] at h
  exact h.congr_fun fun ℓ => hsub (E := ℂ) ℓ _ (hzero ℓ)

/-- The finite mass of the placed history densities of the retained subsets of degree `m + 2` of
the tuples of neutral blocks of order `r + 1`: the premise `hint` of the pre-trim identities. -/
@[expose] def PlaneHintAtRatio (m r : ℕ) (root : Fin (r + 1)) (factor : ℂ) : Prop :=
  ∀ ℓ : Fin (r + 1) → I,
    (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
    ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
    K.degree = m + 2 →
    ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
        (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAtRatio (packet7C3SelectedChart B i) (z j) j K.occurrences K.pick
        (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
        (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
        (fun v => dirs (ℓ v)) H.1.val H.2.val
        (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))

/-- The contracted plane terms of a tuple of order `r + 1`: the retained subsets with a positive
number of pairs. -/
@[expose] noncomputable def planeWickTermAtRatio (c : ℕ → ℂ) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1)) (factor : ℂ)
    (ℓ : Fin (r + 1) → I) : ℂ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
      0 < K.pairs},
    planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
      (fun v => dirs (ℓ v)) α u root factor K.val

/-- The norms of the contracted plane terms of a tuple of order `r + 1`. -/
@[expose] noncomputable def planeWickNormAtRatio (c : ℕ → ℂ) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1)) (factor : ℂ)
    (ℓ : Fin (r + 1) → I) : ℝ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
      0 < K.pairs},
    ‖planeTermAtRatio (packet7C3SelectedChart B i) (z j) j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
      (fun v => dirs (ℓ v)) α u root factor K.val‖

/-- The sum over the number of incoming blocks of the contracted pre-trim plane terms.  The family
`x ↦ ((x.1 + 1)!)⁻¹ * planeWickTermAtRatio …` over the sigma type of the tuples of order `r + 1`
is summable with sum the sum of the symbols of the canonical contracted one-input data and of the
higher-input data with the weights `((r + 2)!)⁻¹`.
PROVEN UNDER FURTHER ASSUMPTIONS: `hint`, `hsumP` and `hsumR` (finite mass of the plane terms in
every order and jointly in the order), `hVflav` (flavour balance of the input kernel), and the
hypotheses of `hasSum_branch_labels_self_flav_atRatio` and `hasSum_branch_labels_branching_flav_atRatio`. -/
theorem hasSum_wick_labels_atRatio (hz : ‖z j‖ < 1)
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
    (hzn : ‖z j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAtRatio B i z j deg col dirs U m r (0 : Fin (r + 1)) 1)
    (hflav : ∀ i' : I,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col i') ∨ U i' = 0)
    (hsumP : ∀ r : ℕ, Summable (planeWickNormAtRatio B i z j deg col dirs U c α u
      (r := r) (0 : Fin (r + 1)) 1))
    (hsumR : Summable (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNormAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
        ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
          planeWickTermAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2)
      (∑' a : JetKernelOneStepCanonicalSelfIndex,
          (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u +
        ∑' r : ℕ, ((Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑' Dd : JetKernelOneStepColorDatum (r + 2),
            (JetKernel.oneStepColorContraction g (r + 2) Dd (fun _ => V)).symbol (m + 1) α u)) := by
  let f : (Σ r : ℕ, Fin (r + 1) → I) → ℂ := fun x =>
    ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
      planeWickTermAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2
  let L : ℕ → ℂ := fun r => Nat.casesOn r
    (∑' a : JetKernelOneStepCanonicalSelfIndex, (JetKernel.oneStepCanonicalSelf g a V).symbol
      (m + 1) α u)
    (fun r' => ∑' Dd : JetKernelOneStepColorDatum (r' + 2),
      (JetKernel.oneStepColorContraction g (r' + 2) Dd (fun _ => V)).symbol (m + 1) α u)
  let ω : ℕ → ℂ := fun r => (Nat.factorial (r + 1) : ℂ)⁻¹
  have hfib : ∀ r : ℕ, HasSum (fun ℓ : Fin (r + 1) → I => f ⟨r, ℓ⟩) (ω r * L r) := by
    intro r
    cases r with
    | zero =>
      have h0 := hasSum_branch_labels_self_flav_atRatio B i z j deg col dirs U hz hdeg2 hdeven V S hκ0 hρ hV
        hExact hVflav c hInv hsize α u huA hcons hzn 0 1 one_ne_zero (hint 0)
        (fun ℓ v => hflav (ℓ v)) (hsumP 0) g hg
      have h1 := h0.mul_left (ω 0)
      simpa [ω, L, f, planeWickTermAtRatio] using h1
    | succ r' =>
      have h0 := hasSum_branch_labels_branching_flav_atRatio B i z j deg col dirs U (r := r' + 1)
        (Nat.le_add_left 1 r') hz hdeg2 hdeven V S hκ0 hρ hV hExact hVflav c hInv hsize α u huA
        hcons hzn 0 1 one_ne_zero (hint (r' + 1)) (fun ℓ v => hflav (ℓ v))
        (hsumP (r' + 1)) g hg
      exact h0.mul_left (ω (r' + 1))
  have hf : Summable f := by
    refine Summable.of_norm_bounded hsumR fun x => ?_
    simp only [f, planeWickTermAtRatio, planeWickNormAtRatio, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsig := hf.hasSum.sigma hfib
  have hshift := (hasSum_nat_add_iff' 1).mpr hsig
  have hω0 : ω 0 = 1 := by simp [ω]
  have h2 : ∑' r' : ℕ, ω (r' + 1) * L (r' + 1) = ∑' x, f x - ω 0 * L 0 := by
    have := hshift.tsum_eq
    simpa using this
  have h3 : ∑' x, f x = ω 0 * L 0 + ∑' r' : ℕ, ω (r' + 1) * L (r' + 1) := by
    rw [h2]
    ring
  rw [hω0, one_mul] at h3
  rw [show (∑' a : JetKernelOneStepCanonicalSelfIndex,
          (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u +
        ∑' r : ℕ, ((Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑' Dd : JetKernelOneStepColorDatum (r + 2),
            (JetKernel.oneStepColorContraction g (r + 2) Dd (fun _ => V)).symbol (m + 1) α u)) =
      ∑' x, f x from h3.symm]
  exact hf.hasSum

/-- The pre-trim identity of one integration step: the symbol of the canonical integration at the
scale `j` is the sum over the carry labels (the input labels) and the contracted labels (the sigma
type of the tuples of order `r + 1`) of the plane label terms.  The first summand is the
label sum of the input kernel (`PlaneLeafSymbolInv`), the second `hasSum_wick_labels_atRatio`, and the
integration symbol follows from `symbol_canonicalIntegration_of_shellControl`.
PROVEN UNDER FURTHER ASSUMPTIONS: those of `hasSum_wick_labels_atRatio` and the flow hypotheses of
`symbol_canonicalIntegration_of_shellControl`: the normalization `ζ` within `ε ≤ 1 / 96` of `1`,
the reserve `hreserve`, and the smallness `(c₁ / cΓ) ‖V‖ ≤ 1` of the input norm. -/
theorem hasSum_integration_labels_atRatio [JetSamplingKernel] (hz : ‖z j‖ < 1)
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
    (hzn : ‖z j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAtRatio B i z j deg col dirs U m r (0 : Fin (r + 1)) 1)
    (hflav : ∀ i' : I,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col i') ∨ U i' = 0)
    (hsumP : ∀ r : ℕ, Summable (planeWickNormAtRatio B i z j deg col dirs U c α u
      (r := r) (0 : Fin (r + 1)) 1))
    (hsumR : Summable (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNormAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j))
    (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s').toReal ≤ 1) :
    HasSum (Sum.elim
        (fun ℓ : I => c (m + 2) *
          planeLabelTerm (packet7C3SelectedChart B i) deg col dirs U (m + 2) ℓ α u)
        (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
          ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
            planeWickTermAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2))
      (((jetKernelCanonicalIntegration (fun _ : ℕ => g)).integration j V).symbol (m + 1) α u) := by
  have hwick := hasSum_wick_labels_atRatio B i z j deg col dirs U hz hdeg2 hdeven V S hκ0 hρ hV hExact
    hVflav c hInv hsize α u huA hcons hzn hint hflav hsumP hsumR g hg
  have hcar := hInv m α u huA hcons
  have hVfin : V.normAt κ ρ s' ≠ ⊤ := hV.ne
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg S.line_pos.le S.gram_pos.le
  subst hg
  have hint' := symbol_canonicalIntegration_of_shellControl S j ρ ε ζ hρ hε hζ hreserve V
    (V.normAt κ ρ s').toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hVfin).ge hlam hsmall m α u
  rw [hint', add_assoc]
  let F : I → ℂ := fun ℓ => c (m + 2) *
    planeLabelTerm (packet7C3SelectedChart B i) deg col dirs U (m + 2) ℓ α u
  let Gf : (Σ r : ℕ, Fin (r + 1) → I) → ℂ := fun x =>
    ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
      planeWickTermAtRatio B i z j deg col dirs U c α u (0 : Fin (x.1 + 1)) 1 x.2
  have e1 : (Sum.elim F Gf ∘ Sum.inl) = F := rfl
  have e2 : (Sum.elim F Gf ∘ Sum.inr) = Gf := rfl
  have h1 : HasSum (Sum.elim F Gf ∘ Sum.inl) (V.symbol (m + 1) α u) := by
    rw [e1]
    exact hcar
  exact HasSum.sum (f := Sum.elim F Gf) h1 (by rw [e2]; exact hwick)

end Labels

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSumNeutral
public import TiltedIsing.Impl.Reference.PlaneFibrePairs
import Mathlib.Tactic

/-! # The pre-trim identity restricted by the number of contracted pairs

Step (b4-datum), pairs predicate. `hasSum_branch_labels_pairs` is
`hasSum_branch_labels_of_neutral_or_zero` with the sums over the retained subsets and over the
lattice data restricted by a predicate `Q` on the number of contracted pairs (the fibre identity
`hasSum_datumTermQ_planeOutput_gen`). The instance `Q = (0 < ·)` is the contracted part (the
shell label `wick` and the canonical self data), `Q = (· = 0)` the carry datum. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The pre-trim identity of one branching order, restricted to the data and the retained subsets
whose number of contracted pairs satisfies `Q`.  Same statement and hypotheses as
`hasSum_branch_labels_of_neutral_or_zero`, with the sums over the retained subsets and over the
lattice data restricted by `Q`, and `hsumP` the finite mass of the restricted plane terms.
PROVEN UNDER FURTHER ASSUMPTIONS: `hsumP`, `hint`, and the flavour neutrality `hneut` of the output
word. -/
theorem hasSum_branch_labels_pairs (Q : ℕ → Prop) [DecidablePred Q] (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {r m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (hneut : ∑ k, referenceFlavorCharge (α k) = 0)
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
  let F : JetKernelOneStepColorDatum (r + 1) → (Fin (r + 1) → I) → ℂ := fun Dd ℓ =>
    if Q Dd.pairs then
      ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
        datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u Dd πin
    else 0
  have hi : ∀ Dd : JetKernelOneStepColorDatum (r + 1), HasSum (F Dd)
      (if Q Dd.pairs then
        (JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u
      else 0) := by
    intro Dd
    by_cases hQ : Q Dd.pairs
    · simp only [F, if_pos hQ]
      exact oneStepColorContraction_symbol_hasSum_datumTerm B i z j deg col dirs U hz Dd V S hκ0
        hρ hV hExact c hInv hsize α u huA hcons g hg
    · simp only [F, if_neg hQ]
      exact hasSum_zero
  have hκ : ∀ (ℓ : Fin (r + 1) → I)
      (K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)))
      (hdeg : K.degree = m + 2),
      ∑ k, planeRetainedMomenta (fun x => α (Fin.cast hdeg x)) (fun x => u (Fin.cast hdeg x)) k
        = 0 := by
    intro ℓ K hdeg
    refine planeRetained_sum_eq_zero_of_neutral (packet7C3SelectedChart B i) _ _ ?_ ?_
    · rw [← hcons]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
    · rw [← hneut]
      exact Fintype.sum_equiv (finCongr hdeg) _ _ (fun a => rfl)
  have hii : ∀ ℓ : Fin (r + 1) → I, HasSum (fun Dd => F Dd ℓ)
      (∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if Q K.pairs then
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K
        else 0) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
    · exact hasSum_datumTermQ_planeOutput_gen Q (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ hall) hall (hκ ℓ)
        hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd, F Dd ℓ = 0 := fun Dd => by
        simp only [F]
        split_ifs
        · exact Finset.sum_eq_zero fun πin _ =>
            datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c
              (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u Dd πin v₀ h0
        · rfl
      have hP0 : ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          (if Q K.pairs then
            planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
              (fun v => dirs (ℓ v)) α u root factor K
          else 0) = 0 :=
        Finset.sum_eq_zero fun K _ => by
          split_ifs
          · exact planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i)
              gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root
              factor K v₀ h0
          · rfl
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  have hnorm : ∀ ℓ : Fin (r + 1) → I,
      HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        if Q Dd.pairs then
          ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
            ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
              (fun v => dirs (ℓ v)) α u Dd πin‖
        else 0)
      (∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        if Q K.pairs then
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖
        else 0) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
    · exact hasSum_datumTermQ_norm_gen Q (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ hall) hall (hκ ℓ)
        hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd : JetKernelOneStepColorDatum (r + 1),
          (if Q Dd.pairs then
            ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
              ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v))
                (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u Dd πin‖
          else 0) = 0 := fun Dd => by
        split_ifs
        · exact Finset.sum_eq_zero fun πin _ => by
            rw [datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c
              (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u Dd πin v₀ h0,
              norm_zero]
        · rfl
      have hP0 : ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          (if Q K.pairs then
            ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
              (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖
          else 0) = 0 :=
        Finset.sum_eq_zero fun K _ => by
          split_ifs
          · rw [planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) gc j c
              (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K v₀
              h0, norm_zero]
          · rfl
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  let G : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) → ℝ := fun p =>
    if Q p.2.pairs then
      ∑ πin : (∀ v, Equiv.Perm (Fin (p.2.degree v + 2))),
        ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (p.1 v)) (fun v => U (p.1 v))
          (fun v => dirs (p.1 v)) α u p.2 πin‖
    else 0
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun p => by
      simp only [G]; split_ifs
      · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      · exact le_rfl)]
    refine ⟨fun ℓ => (hnorm ℓ).summable, ?_⟩
    have : (fun ℓ : Fin (r + 1) → I => ∑' Dd : JetKernelOneStepColorDatum (r + 1), G (ℓ, Dd)) =
        fun ℓ => ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          if Q K.pairs then
            ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
              (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖
          else 0 :=
      funext fun ℓ => (hnorm ℓ).tsum_eq
    rw [this]
    exact hsumP
  have hF : Summable (fun p : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) =>
      F p.2 p.1) := by
    refine Summable.of_norm_bounded hG fun p => ?_
    simp only [F, G]
    split_ifs
    · exact norm_sum_le _ _
    · simp
  have h1 := hF.hasSum.prod_fiberwise hii
  have h2 : HasSum (fun q : JetKernelOneStepColorDatum (r + 1) × (Fin (r + 1) → I) => F q.1 q.2)
      (∑' p : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1), F p.2 p.1) :=
    (Equiv.hasSum_iff (f := fun q : JetKernelOneStepColorDatum (r + 1) × (Fin (r + 1) → I) =>
      F q.1 q.2) (Equiv.prodComm (Fin (r + 1) → I) (JetKernelOneStepColorDatum (r + 1)))).mp
      hF.hasSum
  have h3 := h2.prod_fiberwise hi
  rw [h3.tsum_eq]
  exact h1

end Labels

end TiltedIsing.Impl.Reference.Packet7R1

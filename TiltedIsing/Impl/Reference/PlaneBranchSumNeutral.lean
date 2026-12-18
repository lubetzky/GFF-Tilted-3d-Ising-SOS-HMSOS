-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSum
public import TiltedIsing.Impl.Reference.PlaneZeroBlocks
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import Mathlib.Tactic

/-! # The pre-trim identity for flavour neutral or vanishing incoming blocks

Step (b4-leaf), flavour charge conservation. `hasSum_branch_labels_of_neutral_or_zero` is
`hasSum_branch_labels` with the flavour neutrality of every incoming block weakened to the
invariant `PlaneRowsNeutral` (`neutral or zero`): a tuple with a block of zero coefficient has the
zero lattice term and the zero plane term (`datumTerm_eq_zero_of_exists_zero`,
`planeTerm_eq_zero_of_exists_zero`). Combined with `planeRowsNeutral_shellCoefficients` this closes
the flavour neutrality of the output labels of one step. -/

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

/-- The pre-trim identity of one branching order, for incoming blocks that are flavour neutral or
have the zero coefficient (the invariant `PlaneRowsNeutral`): the same statement as
`hasSum_branch_labels`, with the flavour neutrality `hflav` of the incoming blocks weakened to
`neutral or zero`, and the integrability `hint` required only for tuples of neutral blocks.
PROVEN UNDER FURTHER ASSUMPTIONS: the finite mass `hsumP` of the plane terms, the integrability
`hint`, and the flavour neutrality `hneut` of the output word. -/
theorem hasSum_branch_labels_of_neutral_or_zero (hz : ‖z j‖ < 1)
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
  let F : JetKernelOneStepColorDatum (r + 1) → (Fin (r + 1) → I) → ℂ := fun Dd ℓ =>
    ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
      datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
        (fun v => dirs (ℓ v)) α u Dd πin
  have hi : ∀ Dd : JetKernelOneStepColorDatum (r + 1), HasSum (F Dd)
      ((JetKernel.oneStepColorContraction g (r + 1) Dd (fun _ => V)).symbol (m + 1) α u) :=
    fun Dd => oneStepColorContraction_symbol_hasSum_datumTerm B i z j deg col dirs U hz Dd V S hκ0
      hρ hV hExact c hInv hsize α u huA hcons g hg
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
        planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
    · exact hasSum_datumTerm_planeOutput_gen (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ hall) hall (hκ ℓ)
        hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd, F Dd ℓ = 0 := fun Dd => Finset.sum_eq_zero fun πin _ =>
        datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v))
          (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u Dd πin v₀ h0
      have hP0 : ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K = 0 :=
        Finset.sum_eq_zero fun K _ => planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i)
          gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K v₀
          h0
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  have hnorm : ∀ ℓ : Fin (r + 1) → I,
      HasSum (fun Dd : JetKernelOneStepColorDatum (r + 1) =>
        ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
          ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u Dd πin‖)
      (∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
        ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
          (fun v => dirs (ℓ v)) α u root factor K‖) := fun ℓ => by
    by_cases hall : ∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))
    · exact hasSum_datumTerm_norm_gen (packet7C3SelectedChart B i) z j c α u gc hzj hzn
        (fb := fun v => deg (ℓ v)) (fun v => hdeg2 _) (fun v => hdeven _) (fun v => col (ℓ v))
        (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) root factor hfactor (hint ℓ hall) hall (hκ ℓ)
        hcons
    · obtain ⟨v₀, hv₀⟩ := not_forall.mp hall
      have h0 : U (ℓ v₀) = 0 := (hflav ℓ v₀).resolve_left hv₀
      have hF0 : ∀ Dd : JetKernelOneStepColorDatum (r + 1),
          ∑ πin : (∀ v, Equiv.Perm (Fin (Dd.degree v + 2))),
            ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
              (fun v => dirs (ℓ v)) α u Dd πin‖ = 0 := fun Dd =>
        Finset.sum_eq_zero fun πin _ => by
          rw [datumTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) z j c
            (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u Dd πin v₀ h0,
            norm_zero]
      have hP0 : ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
            (fun v => dirs (ℓ v)) α u root factor K‖ = 0 :=
        Finset.sum_eq_zero fun K _ => by
          rw [planeTerm_eq_zero_of_exists_zero (packet7C3SelectedChart B i) gc j c
            (fun v => col (ℓ v)) (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K v₀ h0,
            norm_zero]
      rw [hP0]
      simp only [hF0]
      exact hasSum_zero
  let G : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) → ℝ := fun p =>
    ∑ πin : (∀ v, Equiv.Perm (Fin (p.2.degree v + 2))),
      ‖datumTerm (packet7C3SelectedChart B i) z j c (fun v => col (p.1 v)) (fun v => U (p.1 v))
        (fun v => dirs (p.1 v)) α u p.2 πin‖
  have hG : Summable G := by
    rw [summable_prod_of_nonneg (fun p => Finset.sum_nonneg fun _ _ => norm_nonneg _)]
    refine ⟨fun ℓ => (hnorm ℓ).summable, ?_⟩
    have : (fun ℓ : Fin (r + 1) → I => ∑' Dd : JetKernelOneStepColorDatum (r + 1), G (ℓ, Dd)) =
        fun ℓ => ∑ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
          ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v))
            (fun v => U (ℓ v)) (fun v => dirs (ℓ v)) α u root factor K‖ :=
      funext fun ℓ => (hnorm ℓ).tsum_eq
    rw [this]
    exact hsumP
  have hF : Summable (fun p : (Fin (r + 1) → I) × JetKernelOneStepColorDatum (r + 1) =>
      F p.2 p.1) := by
    refine Summable.of_norm_bounded hG fun p => ?_
    exact norm_sum_le _ _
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

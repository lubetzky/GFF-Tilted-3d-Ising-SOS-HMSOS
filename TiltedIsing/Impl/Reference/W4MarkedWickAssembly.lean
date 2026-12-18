-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedVertexPermutation
public import TiltedIsing.Impl.Reference.W4MarkedWickSummable
import Mathlib.Tactic

/-! # Assembly of the one-source Wick label sum

`hasSum_markedWick_untrimmed` combines the vertex-dependent label sum `hasSum_markedWick_labels`,
its flattening `hasSum_markedWick_flatten`, the row identity of
`planeTerm_factorial_eq_markedWickLabelSymbol`, the absolute summability
`planeWickNormDep_marked_summable` and the vertex symmetry `hasSum_markIx_of_summable`: the series
over the untrimmed one-source Wick rows of the plane label terms of the rows rescaled by `b₀` is the
sum of the symbols of the marked terms. The hypotheses are the sector data of
`hasSum_markedWick_labels` for a general one-source label family. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- The plane blocks of the one-source sector structure: the ordinary blocks `U 0` in sector zero
and the family `M` in sector one. -/
@[expose] noncomputable def markedPlaneBlocks {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (M : ∀ l : I 1, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    ∀ m (l : I m), VectorMeasure ((Fin (labels.degree m l) ⊕ Fin 0) → ℝ × ℝ) ℂ
  | ⟨0, _⟩, l => U ⟨0, by omega⟩ l
  | ⟨1, _⟩, l => M l

example {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    M (l : I 0) : markedPlaneBlocks labels U M 0 l = U 0 l := rfl

example {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    M (l : I 1) : markedPlaneBlocks labels U M 1 l = M l := rfl

/-- **The one-source Wick label sum.**  For a one-source label family with words `U` and
rescaling `b₀`, the series over the untrimmed Wick rows of the seed factor times the plane label
term of the rescaled field restriction of the row is the sum over `MarkIx` of the symbols of the
marked terms.  The hypotheses are the sector data of `hasSum_markedWick_labels` (`S`, `hκ0`, `hρ`,
`hJ`, `hV`, `hJExact`, `hVExact`, `hJflav`, `hVflav`, `hcarry`, `hVInv`, `hsize0`, `hint`, `hflav`),
the size data of the untrimmed rows `hsize`, the finite mass of the placed history densities
`hmass`, and the summability `hsum` of the symbols of the marked terms. -/
theorem hasSum_markedWick_untrimmed
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℕ → ℂ) (gc : ℂ)
    (hz1 : ‖nativeStepRatio (packet7C3SelectedChart B i) gc 0‖ ≤ 1 / 2)
    (hzj : z 0 = nativeStepRatio (packet7C3SelectedChart B i) gc 0)
    {I : Fin 2 → Type*} [∀ m, Countable (I m)]
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m l, IsFiniteMeasure (U m l).variation] (b₀ : ℂ)
    (J V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true 0)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hJ : J.FiniteAt κ ρ s') (hV : V.FiniteAt κ ρ s')
    (hJExact : J.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) 0))
    (hVExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) 0))
    (hJflav : J.ReferenceFlavorNeutral) (hVflav : V.ReferenceFlavorNeutral)
    (hcarry : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (labels.degree 1) (labels.colors 1)
      (labels.directions 1)
      (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc 0
          U ℓ) (Sum.inl l)) 0 (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) n : ℂ)) J)
    (hVInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (labels.degree 0) (labels.colors 0)
      (labels.directions 0) (U 0) 0
      (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) n : ℂ)) V)
    (hsize0 : PlaneLabelSizeData (packet7C3SelectedChart B i) (labels.degree 0)
      (labels.directions 0) (U 0) (2 * infraredScale (packet7C3SelectedChart B i).shell 0))
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i)
      (nativePositionMarkedUntrimmedDegree labels) (nativePositionMarkedUntrimmedDirections labels)
      (markedPush (nativePositionMarkedUntrimmedDegree labels)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc 0
          U ℓ)) (2 * infraredScale (packet7C3SelectedChart B i).shell 0))
    (hmass : ∀ a : NativePositionMarkedWickIndex labels,
      PlaneHistoryMass (packet7C3SelectedChart B i) gc 0 a.2.val 0
        (fun v => labels.directions _ (a.1.2 v)) (fun v => U _ (a.1.2 v)) 1)
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell 0)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (hint : ∀ r : ℕ, PlaneHintAtDep B i 0 (ι := fun v => I (nativePositionTupleSector 1 v))
      (fun v => labels.degree (nativePositionTupleSector 1 v))
      (fun v => labels.colors (nativePositionTupleSector 1 v))
      (fun v => labels.directions (nativePositionTupleSector 1 v))
      (fun v => markedPlaneBlocks labels U
        (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
          (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc 0
            U ℓ) (Sum.inl l)) (nativePositionTupleSector 1 v))
      gc n (0 : Fin (r + 1)) 1)
    (hflav : ∀ (m : Fin 2) (l : I m),
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (labels.colors m l) ∨
        markedPlaneBlocks labels U
          (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc 0
              U ℓ) (Sum.inl l)) m l = 0)
    (hsum : Summable (fun m : MarkIx (sourceRGIntegration (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true)) 0 =>
      (markedTerm (sourceRGIntegration (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true)) 0 V J m).symbol (n + 1) α u)) :
    HasSum (fun a : NativePositionMarkedWickIndex labels =>
      (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) (n + 2) : ℂ) *
        planeLabelTerm (packet7C3SelectedChart B i) (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedColors labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (markedPush (nativePositionMarkedUntrimmedDegree labels)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc 0
              U ℓ)) (n + 2) (Sum.inr a) α u)
      (∑' m : MarkIx (sourceRGIntegration (packet7C3SelectedChart B i)
          (criticalComplexShells (packet7C3SelectedChart B i) z true)) 0,
        (markedTerm (sourceRGIntegration (packet7C3SelectedChart B i)
          (criticalComplexShells (packet7C3SelectedChart B i) z true)) 0 V J m).symbol
          (n + 1) α u) := by
  classical
  let D := packet7C3SelectedChart B i
  let c : ℕ → ℂ := fun k => (packet7C3SeedPhysicalFactor D k : ℂ)
  let M := markedPush (nativePositionMarkedUntrimmedDegree labels)
    (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D gc 0 U ℓ)
  let Up := markedPlaneBlocks labels U (fun l => M (Sum.inl l))
  have hUp0 : ∀ l, Up 0 l = U 0 l := fun _ => rfl
  have hUp1 : ∀ l, Up 1 l = M (Sum.inl l) := fun _ => rfl
  have hfinM : ∀ ℓ, IsFiniteMeasure (M ℓ).variation := hsize.1
  have hfinUp : ∀ m l, IsFiniteMeasure (Up m l).variation := by
    refine Fin.forall_fin_two.mpr ⟨fun l => ?_, fun l => ?_⟩
    · exact (inferInstance : IsFiniteMeasure (U 0 l).variation)
    · exact hfinM (Sum.inl l)
  have hsizeUp : ∀ m, PlaneLabelSizeData D (labels.degree m) (labels.directions m) (Up m)
      (2 * infraredScale D.shell 0) := by
    refine Fin.forall_fin_two.mpr ⟨hsize0, ?_⟩
    · refine ⟨fun l => hfinM (Sum.inl l), fun N => ?_⟩
      have h := (hsize.2 N).comp_injective
        (i := (Sum.inl : I 1 → I 1 ⊕ NativePositionMarkedWickIndex labels)) Sum.inl_injective
      exact h
  have hdeg2 : ∀ m l, 2 ≤ labels.degree m l := by
    intro m l
    obtain ⟨k, hk⟩ := labels.even m l
    have := labels.positive m l
    omega
  have hz : ‖z 0‖ < 1 := by rw [hzj]; linarith
  have hsums := planeWickNormDep_marked_summable B i 0 gc hz1 labels U b₀ Up hUp0 hUp1 hmass α u
    (R := 2 * infraredScale D.shell 0)
    (by have := hsize; have h0 : 0 < infraredScale D.shell 0 :=
          div_pos D.shell.dStar.property (by positivity)
        positivity)
    (fun k => (huA k).le) hsize
  have h1 := hasSum_markedWick_labels B i z 0 (I := I) labels.degree labels.colors labels.directions
    Up hz hdeg2 labels.even J V S hκ0 hρ hJ hV hJExact hVExact hJflav hVflav c hcarry hVInv
    hsizeUp α u huA hcons gc hzj hz1 hint hflav hsums.1 (fun r => ((Nat.factorial r : ℂ)⁻¹))
    hsums.2 _ rfl
  have h2 := hasSum_markedWick_flatten B i 0 labels.degree labels.colors labels.directions Up gc c
    α u (fun r => ((Nat.factorial r : ℂ)⁻¹)) h1 hsums.2
  have h3 := h2.congr_fun (fun a => (planeTerm_factorial_eq_markedWickLabelSymbol D gc 0 hz1 labels U
    b₀ Up hUp0 hUp1 a (hmass a) α u).symm)
  have h4 := hasSum_markIx_of_summable (fun k => sourceRGShellPairing D (criticalComplexShells D z true k))
    0 J V n α u hsum
  have h5 := h4.tsum_eq
  rw [h5] at h3
  exact h3

end TiltedIsing.Impl.Reference.Packet7R1

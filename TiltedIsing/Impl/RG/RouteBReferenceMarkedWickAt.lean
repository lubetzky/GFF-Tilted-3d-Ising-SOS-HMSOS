-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedWickAssembly
import TiltedIsing.Impl.Reference.W4MarkedWickSummable
import TiltedIsing.Impl.Reference.W4MarkedRowIdentity
import TiltedIsing.Impl.Reference.W4MarkedVertexPermutation
import TiltedIsing.Impl.Reference.W4MarkedUntrimmedParts

/-! # The untrimmed plane Wick sum at an arbitrary receiving depth -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

/-- Reassemble the untrimmed one-source Wick labels at the current shell.
The physical factors, native field divisor and rooted factorial belong
to that shell and to the given incoming words. -/
theorem routeB_hasSum_markedWick_untrimmed_at
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (B : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (z : ℕ → ℂ) (gc : ℂ) (j : ℕ)
    (hz1 : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    {I : Fin 2 → Type*} [∀ m, Countable (I m)]
    (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    [∀ m l, IsFiniteMeasure (U m l).variation] (b₀ : ℂ)
    (J V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hJ : J.FiniteAt κ ρ s') (hV : V.FiniteAt κ ρ s')
    (hJExact : J.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hJflav : J.ReferenceFlavorNeutral) (hVflav : V.ReferenceFlavorNeutral)
    (hcarry : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (labels.degree 1) (labels.colors 1)
      (labels.directions 1)
      (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
          U ℓ) (Sum.inl l)) j (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) n : ℂ)) J)
    (hVInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) (labels.degree 0) (labels.colors 0)
      (labels.directions 0) (U 0) j
      (fun n => (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) n : ℂ)) V)
    (hsize0 : PlaneLabelSizeData (packet7C3SelectedChart B i) (labels.degree 0)
      (labels.directions 0) (U 0) (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i)
      (nativePositionMarkedUntrimmedDegree labels) (nativePositionMarkedUntrimmedDirections labels)
      (markedPush (nativePositionMarkedUntrimmedDegree labels)
        (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
          U ℓ)) (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    (hmass : ∀ a : NativePositionMarkedWickIndex labels,
      PlaneHistoryMass (packet7C3SelectedChart B i) gc j a.2.val 0
        (fun v => labels.directions _ (a.1.2 v)) (fun v => U _ (a.1.2 v)) 1)
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (hint : ∀ r : ℕ, PlaneHintAtDep B i j (ι := fun v => I (nativePositionTupleSector 1 v))
      (fun v => labels.degree (nativePositionTupleSector 1 v))
      (fun v => labels.colors (nativePositionTupleSector 1 v))
      (fun v => labels.directions (nativePositionTupleSector 1 v))
      (fun v => markedPlaneBlocks labels U
        (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
          (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
            U ℓ) (Sum.inl l)) (nativePositionTupleSector 1 v))
      gc n (0 : Fin (r + 1)) 1)
    (hflav : ∀ (m : Fin 2) (l : I m),
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (labels.colors m l) ∨
        markedPlaneBlocks labels U
          (fun l => markedPush (nativePositionMarkedUntrimmedDegree labels)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
              U ℓ) (Sum.inl l)) m l = 0)
    (hsum : Summable (fun m : MarkIx (sourceRGIntegration (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true)) j =>
      (markedTerm (sourceRGIntegration (packet7C3SelectedChart B i)
        (criticalComplexShells (packet7C3SelectedChart B i) z true)) j V J m).symbol (n + 1) α u)) :
    HasSum (fun a : NativePositionMarkedWickIndex labels =>
      (packet7C3SeedPhysicalFactor (packet7C3SelectedChart B i) (n + 2) : ℂ) *
        planeLabelTerm (packet7C3SelectedChart B i) (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedColors labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (markedPush (nativePositionMarkedUntrimmedDegree labels)
            (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels (packet7C3SelectedChart B i) gc j
              U ℓ)) (n + 2) (Sum.inr a) α u)
      (∑' m : MarkIx (sourceRGIntegration (packet7C3SelectedChart B i)
          (criticalComplexShells (packet7C3SelectedChart B i) z true)) j,
        (markedTerm (sourceRGIntegration (packet7C3SelectedChart B i)
          (criticalComplexShells (packet7C3SelectedChart B i) z true)) j V J m).symbol
          (n + 1) α u) := by
  classical
  let D := packet7C3SelectedChart B i
  let c : ℕ → ℂ := fun k => (packet7C3SeedPhysicalFactor D k : ℂ)
  let M := markedPush (nativePositionMarkedUntrimmedDegree labels)
    (fun ℓ => b₀ • nativePositionMarkedUntrimmedRows labels D gc j U ℓ)
  let Up := markedPlaneBlocks labels U (fun l => M (Sum.inl l))
  have hUp0 : ∀ l, Up 0 l = U 0 l := fun _ => rfl
  have hUp1 : ∀ l, Up 1 l = M (Sum.inl l) := fun _ => rfl
  have hfinM : ∀ ℓ, IsFiniteMeasure (M ℓ).variation := hsize.1
  have hfinUp : ∀ m l, IsFiniteMeasure (Up m l).variation := by
    refine Fin.forall_fin_two.mpr ⟨fun l => ?_, fun l => ?_⟩
    · exact (inferInstance : IsFiniteMeasure (U 0 l).variation)
    · exact hfinM (Sum.inl l)
  have hsizeUp : ∀ m, PlaneLabelSizeData D (labels.degree m) (labels.directions m) (Up m)
      (2 * infraredScale D.shell j) := by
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
  have hz : ‖z j‖ < 1 := by rw [hzj]; linarith
  have hsums := planeWickNormDep_marked_summable B i j gc hz1 labels U b₀ Up hUp0 hUp1 hmass α u
    (R := 2 * infraredScale D.shell j)
    (by have := hsize; have h0 : 0 < infraredScale D.shell j :=
          div_pos D.shell.dStar.property (by positivity)
        positivity)
    (fun k => (huA k).le) hsize
  have h1 := hasSum_markedWick_labels B i z j (I := I) labels.degree labels.colors labels.directions
    Up hz hdeg2 labels.even J V S hκ0 hρ hJ hV hJExact hVExact hJflav hVflav c hcarry hVInv
    hsizeUp α u huA hcons gc hzj hz1 hint hflav hsums.1 (fun r => ((Nat.factorial r : ℂ)⁻¹))
    hsums.2 _ rfl
  have h2 := hasSum_markedWick_flatten B i j labels.degree labels.colors labels.directions Up gc c
    α u (fun r => ((Nat.factorial r : ℂ)⁻¹)) h1 hsums.2
  have h3 := h2.congr_fun (fun a => (planeTerm_factorial_eq_markedWickLabelSymbol D gc j hz1 labels U
    b₀ Up hUp0 hUp1 a (hmass a) α u).symm)
  have h4 := hasSum_markIx_of_summable (fun k => sourceRGShellPairing D (criticalComplexShells D z true k))
    j J V n α u hsum
  have h5 := h4.tsum_eq
  rw [h5] at h3
  exact h3

/-- Join the carried source labels and the Wick rows before applying
the outgoing field divisor or the local receiving subtraction. -/
theorem routeB_untrimmed_planeLeafSymbolInv_of_wick [JetSamplingKernel]
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
    (b : ℂ) (V J : JetKernel D.shell.p) :
    let deg := nativePositionMarkedUntrimmedDegree labels
    let col := nativePositionMarkedUntrimmedColors labels
    let dirs := nativePositionMarkedUntrimmedDirections labels
    let M := markedPush deg (fun l => b • nativePositionMarkedUntrimmedRows labels D g j U l)
    let c := fun n => (packet7C3SeedPhysicalFactor D n : ℂ)
    let A := sourceRGIntegration D (criticalComplexShells D z true)
    let K := J.add (JetKernel.tsum (markedTerm A j V J))
    ∀ {κ ρ c₁ cΓ x m : ℝ}, 0 < κ → 0 < ρ →
    JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ (infraredScale D.shell j) c₁ cΓ →
    (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    0 ≤ x → 0 ≤ m → c₁ / cΓ * x ≤ 1 →
    V.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x →
    J.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal m →
    PlaneLeafSymbolInv D (labels.degree 1) (labels.colors 1) (labels.directions 1)
      (fun l => M (Sum.inl l)) j c J →
    (∀ (d : ℕ) (β : Fin (d+2) → Fin 4) (p : Fin (d+2) → ℝ × ℝ),
      (∀ k, momentumNorm (D.A (p k)) < 2 * infraredScale D.shell j) →
      (∑ k, infraredPhysicalMomenta D.shell.p β p k) = 0 →
      HasSum (fun l : NativePositionMarkedWickIndex labels =>
        c (d+2) * planeLabelTerm D deg col dirs M (d+2) (Sum.inr l) β p)
        (∑' a, (markedTerm A j V J a).symbol (d+1) β p)) →
    PlaneLeafSymbolInv D deg col dirs M j c K := by
  intro deg col dirs M c A K κ ρ c₁ cΓ x m hκ hρ G hReserve hx hm hSmall hV hJ hCarry hWick
    d β p hp hc
  have hCarry' : HasSum (fun l : I 1 =>
      c (d+2) * planeLabelTerm D deg col dirs M (d+2) (Sum.inl l) β p)
      (J.symbol (d+1) β p) :=
    (hCarry d β p hp hc).congr_fun
      (fun l => congrArg (c (d+2) * ·) (planeLabelTerm_untrimmed_inl labels D M (d+2) l β p))
  have hSymbol : K.symbol (d+1) β p = J.symbol (d+1) β p +
      ∑' a, (markedTerm A j V J a).symbol (d+1) β p :=
    markedStep_symbol_of_shellControl D z j hκ hρ G hReserve V J hx hm hSmall hV hJ d β p
  rw [hSymbol]
  exact HasSum.sum hCarry' (hWick d β p hp hc)

end TiltedIsing.Impl.Reference.Packet7R1

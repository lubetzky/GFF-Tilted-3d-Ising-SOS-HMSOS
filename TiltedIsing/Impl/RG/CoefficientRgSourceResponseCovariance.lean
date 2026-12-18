-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.FirstStepFamilyData
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Translation covariance of the sampled bulk-source response -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem coefficientRgProducerSourceLimit_firstStep_translate
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {E E' : Finset CoefficientRgEdge} (d : HexCoord)
    (hE : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    coefficientRgProducerSourceLimit D shells H V w E'
        (initialSourceShiftField (initialSourceShift d hE) A) =
      coefficientRgProducerSourceLimit D shells H V w E A := by
  intro w
  let A' := initialSourceShiftField (initialSourceShift d hE) A
  let t := selectedPatchFourierCoord d
  have hw (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S)
      (m : CoefficientRgFirstStepPlanarMultiIndex) :
      w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) =
        w S m * initialEndpoint_transportSign (firstBulkFieldTranslation d) S :=
    movingFirstStepBulkKernel_translate Q K L M sites y d S hS m
  have hUV : coefficientRgFirstStepUltravioletSource w E' A' =
      coefficientRgFirstStepUltravioletSource w E A := by
    have h := initialSourceShift_part w d ∅ (hw ∅ (by simp [FirstTreePhysicalSupport])) hE A
    have hsign : initialEndpoint_transportSign (firstBulkFieldTranslation d) ∅ = 1 := by
      unfold initialEndpoint_transportSign
      let v : Fin 0 → FieldOccurrence := firstBulkFieldTranslation d ∘ initialEndpoint_supportTuple ∅
      change initialEndpoint_orderingSign v = 1
      obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign v (fun i => i.elim0)
      rw [hσ, Subsingleton.elim σ (1 : Equiv.Perm (Fin 0))]
      simp
    simpa only [coefficientRgFirstStepUltravioletSource, A', Finset.image_empty, hsign, mul_one] using h
  have hδ : SourceRGRawTranslates D.shell.p t
      (coefficientRgFirstStepSourceField w D.shell.p A')
      (coefficientRgFirstStepSourceField w D.shell.p A) := by
    intro n a x
    have h := initialSourceShift_field w d hw D.shell.p n a x hE A
    dsimp only at h
    have hphase : infraredFermiPhase D.shell.p (fun i => (a i).1) (fun _ => t) =
        renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) t := by
      rw [show (fun _ : Fin n => t) = (fun _ => (0 : ℤ × ℤ) + t) by simp,
        infraredFermiPhase_translate]
      simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot, jetWordMomentum,
        renormalizedLatticeCharacter]
    change coefficientRgFirstStepSourceField w D.shell.p A' n a (fun i => x i + t) =
      infraredFermiPhase D.shell.p (fun i => (a i).1) (fun _ => t) *
        coefficientRgFirstStepSourceField w D.shell.p A n a x at h
    rw [hphase, mul_comm] at h
    exact h
  unfold coefficientRgProducerSourceLimit coefficientRgSourceSeriesLimit
  rw [hUV]
  exact congrArg (_ + ·) (tsum_congr fun j =>
    sourceRGSourceOnlyScaleTerm_translate D shells H V
      (coefficientRgFirstStepSourceField w D.shell.p) (coefficientRgFirstStepSourceField w D.shell.p)
      t A A' hδ j)

/-- The connected response on the actual matched moving first-step
kernel is invariant under a common translation of its edge labels.
The ultraviolet increment and each signed running scalar are invariant
after the same source-coordinate permutation, which transports the
iterated derivatives at zero (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem coefficientRgProducerResponse_movingFirstStep_translation_covariant
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    coefficientRgProducerResponse D shells H V w m (fun i => ((e i).1 + d, (e i).2)) =
      coefficientRgProducerResponse D shells H V w m e := by
  classical
  intro w
  let e' (i : Fin m) := movingSourceEdgeShift d (e i)
  let E := coefficientRgEdgeTupleSupport e
  let E' := coefficientRgEdgeTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgEdgeTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let T : CoefficientRgFiniteSource E ≃L[ℂ] CoefficientRgFiniteSource E' :=
    { (initialSourceShiftField b).toLinearMap with
      invFun := initialSourceShiftField b.symm
      left_inv := fun A => by
        funext j
        change A (b.symm (b j)) = A j
        rw [Equiv.symm_apply_apply]
      right_inv := fun A => by
        funext j
        change A (b (b.symm j)) = A j
        rw [Equiv.apply_symm_apply]
      continuous_toFun := (initialSourceShiftField b).continuous
      continuous_invFun := (initialSourceShiftField b.symm).continuous }
  have hT (A : CoefficientRgFiniteSource E) :
      T A = initialSourceShiftField b A := rfl
  let G := coefficientRgProducerSourceLimit D shells H V w E
  let G' := coefficientRgProducerSourceLimit D shells H V w E'
  have hG : G' ∘ T = G := by
    funext A
    change G' (T A) = G A
    rw [hT]
    exact coefficientRgProducerSourceLimit_firstStep_translate Q K L M sites y D shells H V d hE A
  let u (i : Fin m) : E := ⟨e i, mem_coefficientRgEdgeTupleSupport e i⟩
  have hd (i : Fin m) : T (Pi.single (u i) 1) = Pi.single (b (u i)) 1 := by
    rw [hT]
    funext j
    change (Pi.single (u i) 1 : CoefficientRgFiniteSource E) (b.symm j) = _
    by_cases hj : j = b (u i)
    · subst j
      simp
    · have hn : b.symm j ≠ u i := fun h => hj (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hn, hj]
  have he := T.iteratedFDerivWithin_comp_right G' (s := Set.univ)
    uniqueDiffOn_univ (x := 0) (Set.mem_univ _) m
  rw [hG, Set.preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ, map_zero] at he
  change iteratedFDeriv ℂ m G' 0 (fun i => Pi.single (b (u i)) 1) =
    iteratedFDeriv ℂ m G 0 (fun i => Pi.single (u i) 1)
  rw [he, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [ContinuousLinearEquiv.coe_coe, hd]

end TiltedIsing.Impl.RG

end

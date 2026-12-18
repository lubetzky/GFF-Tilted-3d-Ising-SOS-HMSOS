-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPlacedIdentity
import TiltedIsing.Impl.Reference.GMT17PureLocalProbeBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import all TiltedIsing.Impl.Reference.C3WardVacuumDilation
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

/-! # Splitting the actual restored words for the centered readout -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Split the actual substituted position probe into its fast and
external components on the native exterior carrier. The sign and
orientation of the C.3 probe are present in both components. -/
theorem nativeCentered_split_shift_retainedProbe
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) :
    let v := packet7C3RetainedPositionProbe c L T a β y
    (LinearMap.prod xiGen phiGen) (shiftGen v) =
      (nativeCenteredFastProbe c L T a β y, phiGen v) := by
  classical
  intro v
  let N (p : Fin (irDim c L)) : ℂ :=
    packet7C3RetainedPositionProbe c L T a β y (phiIdx p (!β.2))
  have hv : v = ∑ p : Fin (irDim c L), N p • Pi.single (phiIdx p (!β.2)) 1 := by
    unfold v
    rw [← Equiv.sum_comp (irEquiv c L) _]
    apply Finset.sum_congr rfl
    intro p _
    let C : ℂ := if decide (p.2 = 1) = β.1 then
      ((T : ℂ)^2)⁻¹ * Complex.exp
        (referenceDensityTorusRawFourierPhase T p.1.val (if β.2 then y else -y)) else 0
    change C • ((if β.2 then -a⁻¹ else a⁻¹) •
      Pi.single (phiIdx (irEquiv c L p) (!β.2)) 1) =
      N (irEquiv c L p) • Pi.single (phiIdx (irEquiv c L p) (!β.2)) 1
    rw [smul_smul]
    congr 1
    simp only [N, wardRetainedPositionProbe_apply, Equiv.symm_apply_apply, C]
    split_ifs <;> ring
  rw [hv, map_sum, map_sum, map_sum]
  apply Prod.ext
  · simp only [Finset.sum_apply, map_smul, split_shift_phiIdx, Prod.fst_sum,
      Prod.smul_fst]
    cases hc : β.2
    · simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        nativeCenteredFastProbe, N]
    · simp only [hc, Bool.not_true, ite_true, Bool.false_eq_true, ite_false,
        nativeCenteredFastProbe, N]
  · simp only [map_smul, split_shift_phiIdx, Prod.snd_sum, Prod.smul_snd]

/-- The slow component of a restored position probe is entirely on the
external carrier and embeds back into the original native probe. -/
theorem nativeCentered_phiEmbedGen_retainedProbe
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) :
    phiEmbedGen (phiGen (packet7C3RetainedPositionProbe c L T a β y)) =
      packet7C3RetainedPositionProbe c L T a β y := by
  classical
  simp only [packet7C3RetainedPositionProbe, map_sum, map_smul, SiteCluster.phiEmbedGen_phiGen_phiIdx]

/-- Under the vacuum readout, one may set every external component of a
substituted restored word to zero before the cumulant. This uses the
same fast covariance and therefore the same centered shell pencil. -/
theorem nativeCenteredVacuum_cumulant_eq_unretained
    {b : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ) :
    let X (i : Fin b) := ExteriorAlgebra.ιMulti ℂ (f i) fun l =>
      packet7C3RetainedPositionProbe c L T a (β i l) (y i (.inl l))
    scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
      (fun i => splitAlg (substitute (X i))))) =
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
        (fun i => nativeCenteredPlacedWord c L T a β
          (fun _ _ => (none : Option (Fin 0)))
          (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) i (y i)))) := by
  intro X
  let Z : GeneratorSpace (irDim c L) →ₗ[ℂ] GeneratorSpace (irDim c L) := 0
  let B := (LinearMap.id : GeneratorSpace (irDim c L) →ₗ[ℂ] _).prodMap Z
  have hword (i : Fin b) : ExteriorAlgebra.map B (splitAlg (substitute (X i))) =
      nativeCenteredPlacedWord c L T a β (fun _ _ => (none : Option (Fin 0)))
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) i (y i) := by
    simp only [X, splitAlg, substitute, ExteriorAlgebra.map_apply_ιMulti, Function.comp_def]
    unfold nativeCenteredPlacedWord
    congr 1
    funext l
    rw [nativeCentered_split_shift_retainedProbe]
    rfl
  rw [← show (fun i => ExteriorAlgebra.map B (splitAlg (substitute (X i)))) =
      (fun i => nativeCenteredPlacedWord c L T a β (fun _ _ => (none : Option (Fin 0)))
        (Fin.elim0 : Fin 0 → GeneratorSpace (irDim c L)) i (y i)) from funext hword]
  rw [show B = LinearMap.id.prodMap Z from rfl, gaussianCovarianceJointCumulant_map_external]
  simp only [scalarPart_phiEmbed, SiteCluster.algebraMapInv_map]

end TiltedIsing.Impl.Reference.Packet7R1

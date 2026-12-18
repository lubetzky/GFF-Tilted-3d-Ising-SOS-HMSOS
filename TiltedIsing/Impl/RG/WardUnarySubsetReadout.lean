-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteUnaryCoefficient
public import TiltedIsing.Impl.RG.WardUnarySubsetDensity
public import TiltedIsing.Impl.RG.WardRootedUnaryReadout
import all TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.GMT17PureLocalSiteBridge
import Mathlib.Tactic

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The absolute unary coefficient reads out to its exact signed native
subset cumulant, with the incoming field division applied once. -/
theorem wardAbsoluteUnaryCoefficient_coord
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {f m : ℕ} (hf : Even f) {β : Fin f → Bool × Bool}
    (K : NativePositionRetainedSubset (fun _ : Fin 1 => f) (fun _ => β))
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation]
    (ζ : ℂ) (u : Finset (Fin (4*irDim (packet7InitialRadius D) L))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let V (y : Slots f m) (i : Fin f) :=
      nativeOrdinaryOccurrenceJet c L T a (β i) ((dirs i).map E) (y (.inl i))
    let F (y : Slots f m) (i : Fin f) :=
      nativeOrdinaryFastJet c L T a (β i) ((dirs i).map E) (y (.inl i))
    (basis _).coord u (rootedJetWord D L K.colors (K.directions (fun _ => dirs))
      (K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
        (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => ζ) 1)) =
      ζ^(f/2) * (∫ᵛ y, (basis _).coord u (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun _ : Fin 1 => ExteriorAlgebra.ιMulti ℂ f
          (fun l => if l ∈ K.slots 0 then (0, phiGen (V y l)) else (F y l, 0)))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U]) := by
  intro c T a E V F
  rw [coord_rootedJetWord]
  let G (x : Slots K.degree m) := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
    K.colors (fun l => ((K.directions (fun _ => dirs)) l).map E) (x ∘ Sum.inl)
  obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) K.colors (fun l => ((K.directions (fun _ => dirs)) l).map E)
  have hG : Measurable G := hm.comp
    (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin K.degree ⊕ Fin m))
  change (∫ᵛ x, G x ∂[ContinuousLinearMap.mul ℝ ℂ;
    K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
      (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => ζ) 1]) = _
  rw [wardAbsoluteUnaryCoefficient_pair D g j hL hz K dirs hDirs U ζ G hG Bd
    (fun x => hBd (x ∘ Sum.inl))]
  congr 1
  refine congrArg (fun H : Slots f m → ℂ => ∫ᵛ y, H y ∂[ContinuousLinearMap.mul ℝ ℂ; U]) ?_
  funext y
  dsimp only
  rw [wardUnarySubset_cumulant_eq_density D g j L hf K dirs y, map_smul, map_smul, smul_eq_mul]
  rw [mul_comm]
  congr 1
  unfold G nativeOrdinaryLabelledRetainedRead
  rw [phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
  congr 2
  funext l
  exact (labelled_phiEmbedGen_occurrenceJet c L T a (K.colors l)
    (((K.directions (fun _ => dirs)) l).map E) (y (.inl (K.pick (.inr (.inr l))).2))).symm

end TiltedIsing.Impl.RG.Weak51.WardMerger

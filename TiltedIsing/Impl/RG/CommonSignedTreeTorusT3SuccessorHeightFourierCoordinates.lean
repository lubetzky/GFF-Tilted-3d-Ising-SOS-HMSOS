-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightPair
public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceWickSymmetry
public import TiltedIsing.Impl.RG.TorusFirstStepSiteMode
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer TiltedIsing.Impl.Height MeasureTheory

/-- The isometry `(p₁,p₂) ↦ (p₁,-p₂)` from height momenta to the
momenta dual to `torusFirstStepModeCoordinates`. -/
noncomputable def packet8ModeMomentum : HeightTestPlane ≃ₗᵢ[ℝ] HeightTestPlane :=
  referenceSamplingFlavorReflection

private theorem packet8ModeMomentum_coordinates (p : HeightTestPlane) :
    packet8ModeMomentum p 0 = p 0 ∧ packet8ModeMomentum p 1 = -p 1 := by
  obtain ⟨z, rfl⟩ := Complex.orthonormalBasisOneI.repr.surjective p
  have coords (w : ℂ) :
      (Complex.orthonormalBasisOneI.repr w 0, Complex.orthonormalBasisOneI.repr w 1) =
        (w.re, w.im) := by
    exact congrArg (fun a : Fin 2 → ℝ => (a 0, a 1))
      (Complex.orthonormalBasisOneI_repr_apply w)
  rw [packet8ModeMomentum, referenceSamplingFlavorReflection, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  have hre (w : ℂ) : Complex.orthonormalBasisOneI.repr w 0 = w.re := congrArg Prod.fst (coords w)
  have him (w : ℂ) : Complex.orthonormalBasisOneI.repr w 1 = w.im := congrArg Prod.snd (coords w)
  rw [hre, hre, him, him]
  exact ⟨rfl, rfl⟩

/-- Duality of the chart changes on displacements and momenta. This also
applies to the negative phase of a density endpoint at a Fermi point. -/
theorem packet8ModeMomentum_angle (p : HeightTestPlane) (x : HexCoord) :
    heightTestAngle p (torusFirstStepModeCoordinates x) =
      heightTestAngle (packet8ModeMomentum p) x := by
  obtain ⟨h₀, h₁⟩ := packet8ModeMomentum_coordinates p
  unfold heightTestAngle
  simp only [h₀, h₁, torusFirstStepModeCoordinates,
    AddEquiv.coe_mk, Equiv.coe_fn_mk, Int.cast_neg, mul_neg, neg_mul]

/-- The Fourier phase in the source mode coordinates is the height Fourier
phase at the dual momentum. In particular this changes the momentum before
any projection of the ordered edge covariance. -/
theorem packet8ModeMomentum_phase (p : HeightTestPlane) (x : HexCoord) :
    heightTestPhase p (torusFirstStepModeCoordinates x) =
      heightTestPhase (packet8ModeMomentum p) x := by
  simp only [heightTestPhase, packet8ModeMomentum_angle]

private theorem packet8ModeMomentum_apply_apply (p : HeightTestPlane) :
    packet8ModeMomentum (packet8ModeMomentum p) = p := by
  have hp := packet8ModeMomentum_coordinates p
  have hpp := packet8ModeMomentum_coordinates (packet8ModeMomentum p)
  ext i
  fin_cases i
  · exact hpp.1.trans hp.1
  · change packet8ModeMomentum (packet8ModeMomentum p) 1 = p 1
    exact hpp.2.trans (by rw [hp.2, neg_neg])

private theorem packet8ModeMomentum_preimage_square :
    packet8ModeMomentum ⁻¹' heightSpectralSquare = heightSpectralSquare := by
  ext p
  obtain ⟨h₀, h₁⟩ := packet8ModeMomentum_coordinates p
  change (∀ i, |packet8ModeMomentum p i| ≤ Real.pi) ↔ ∀ i, |p i| ≤ Real.pi
  simp only [Fin.forall_fin_two, h₀, h₁, abs_neg]

private theorem packet8ModeMomentum_integral (f : HeightTestPlane → ℂ) :
    (∫ p in heightSpectralSquare, f (packet8ModeMomentum p)) =
      ∫ p in heightSpectralSquare, f p := by
  have hs : MeasurableSet heightSpectralSquare := by
    simpa only [heightSpectralSquare, Fin.forall_fin_two, Set.ofPred_and] using
      (measurableSet_le (by fun_prop : Measurable fun p : HeightTestPlane => |p 0|)
        measurable_const).inter
      (measurableSet_le (by fun_prop : Measurable fun p : HeightTestPlane => |p 1|)
        measurable_const)
  have hv := packet8ModeMomentum.measurePreserving
  have hr : MeasurePreserving packet8ModeMomentum (volume.restrict heightSpectralSquare)
      (volume.restrict heightSpectralSquare) := by
    refine ⟨hv.measurable, ?_⟩
    have h := Measure.restrict_map (μ := volume) hv.measurable hs
    rw [hv.map_eq, packet8ModeMomentum_preimage_square] at h
    exact h.symm
  exact hr.integral_comp packet8ModeMomentum.toHomeomorph.measurableEmbedding f

/-- The contact-inclusive gradient pair from an inverse Fourier identity
written in bulk mode coordinates. The shift is in height coordinates, and
the bulk matrix is pulled back by the dual reflection at every momentum. -/
theorem packet8HeightPair_fourier_of_modeEdgeFourier (ν : StationaryErgodicLozengeLaw)
    (S : HeightTestPlane → Fin 3 → Fin 3 → ℂ)
    (hEdge : ∀ e f : CoefficientRgEdge,
      Complex.ofReal (∫ M, packet8CenteredEdgePair ν e f M ∂ν.measure) =
        (∫ p in heightSpectralSquare,
          heightTestPhase p (torusFirstStepModeCoordinates (e.1 - f.1)) * S p e.2 f.2) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
    (x y : HexCoord) (i j : Fin 2) :
    Complex.ofReal (∫ M, packet8HeightIncrement ν M x i * packet8HeightIncrement ν M y j
      ∂ν.measure) =
      (∫ p in heightSpectralSquare, heightTestPhase p (x - y) *
        (heightTestPhase p (packet8HeightAnchor i - packet8HeightAnchor j) *
          S (packet8ModeMomentum p) i.castSucc j.castSucc)) /
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
  refine packet8HeightPair_fourier_of_edgeFourier ν (fun p => S (packet8ModeMomentum p)) ?_ x y i j
  intro e f
  rw [hEdge]
  simp_rw [packet8ModeMomentum_phase]
  congr 1
  symm
  calc
    _ = ∫ p in heightSpectralSquare,
        heightTestPhase (packet8ModeMomentum p) (e.1 - f.1) *
          S (packet8ModeMomentum (packet8ModeMomentum p)) e.2 f.2 :=
      (packet8ModeMomentum_integral (fun p =>
        heightTestPhase p (e.1 - f.1) * S (packet8ModeMomentum p) e.2 f.2)).symm
    _ = _ := by simp only [packet8ModeMomentum_apply_apply]

end TiltedIsing.Impl.RG

end

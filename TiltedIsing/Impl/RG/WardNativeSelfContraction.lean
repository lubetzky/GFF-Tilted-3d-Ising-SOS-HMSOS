-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRootedUnarySum
public import TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.RG.WardRootedCarryReadout
import all TiltedIsing.Impl.RG.WardRootedDecomposition
import all TiltedIsing.Impl.Reference.FreeInsertion
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem rootedJetWord_complex_smul (D : AdaptedInfraredCutoffData) (L : ℝ)
    {f m : ℕ} (β : Fin f → Bool × Bool) (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation] (z : ℂ) :
    rootedJetWord D L β dirs (z • U) = z • rootedJetWord D L β dirs U := by
  classical
  apply (basis _).ext_elem_iff.mpr
  intro u
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_smul, smul_eq_mul,
    coord_rootedJetWord, coord_rootedJetWord]
  let c := packet7InitialRadius D
  let T := c/2*L
  let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  let test := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u)
    β (fun l => (dirs l).map ![(1,0),(0,1)])
  let F (y : Slots f m) := test (y ∘ Sum.inl)
  change (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; z • U]) =
    z * ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun l => (dirs l).map ![(1,0),(0,1)])
  have hF : Measurable F := hm.comp
    (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin m))
  have hBound (y : Slots f m) : ‖F y‖ ≤ Bd := hBd (y ∘ Sum.inl)
  rw [coefficientPair_complex_smul U z F hF Bd hBound]
  exact referenceUV_pair_const_mul U F
    (Integrable.of_bound hF.aestronglyMeasurable Bd (Filter.Eventually.of_forall hBound)) z

/-- The exact self-contraction on one rooted word is represented by its
proper positive-degree subset coefficients, with the native incoming
divisor and the scalar removed by the native logarithmic update. -/
theorem nativeSelfContraction_eq_rootedSubsetSum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    {f m : ℕ} (hf : Even f) (hpos : 0 < f) (β : Fin f → Bool × Bool)
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ l, (dirs l).length ≤ 2)
    (U : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure U.variation] :
    let ζ := (nativeDivisor D g j)⁻¹
    nativeSelfContraction D g L j (rootedJetWord D L β dirs U) =
      ∑ K : NativePositionProperUnarySubset β,
        rootedJetWord D L K.val.colors (K.val.directions (fun _ => dirs))
          (K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
            (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => ζ) 1) := by
  classical
  intro ζ
  let X := rootedJetWord D L β dirs U
  let C := nativeReceivingCovariance D g L j
  let R (q : ℂ) (K : NativePositionProperUnarySubset β) :=
    rootedJetWord D L K.val.colors (K.val.directions (fun _ => dirs))
      (K.val.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun _ => dirs)
        (fun l : Fin m => ⟨0,l⟩) (fun _ => U) (fun _ => q) 1)
  have hScale : rescaleEven ζ X = ζ^(f/2) • X := by
    rw [show X = rootedJetWord D L β dirs U from rfl, rootedJetWord_rescaleEven, rootedJetWord_complex_smul]
  change nativeSelfContraction D g L j X = ∑ K, R ζ K
  apply (basis _).ext_elem_iff.mpr
  intro u
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, map_sum]
  by_cases hu : u = ∅
  · subst u
    have hX : scalarPart X = 0 :=
      coord_rootedJetWord_eq_zero_of_degree_ne D L β dirs U ∅
        (by simpa only [Finset.card_empty] using hpos.ne)
    have hR (K : NativePositionProperUnarySubset β) : (basis _).coord ∅ (R ζ K) = 0 :=
      coord_rootedJetWord_eq_zero_of_degree_ne D L _ _ _ ∅
        (by simpa only [Finset.card_empty] using K.val.degree_pos.ne)
    change scalarPart (gmt20NativeLogInsertion 1 (partialWick C (substitute (rescaleEven ζ X))) -
      rescaleEven ζ X) = _
    simp only [map_sub, scalarPart_gmt20NativeLogInsertion, scalarPart_rescaleEven, hX, sub_zero,
      hR, Finset.sum_const_zero]
  · have h0 : (basis _).coord u 1 = 0 := by
      rw [← basis_empty, coord_basis, ite_eq_right (Ne.symm hu)]
    have hRow (K : NativePositionProperUnarySubset β) :
        (basis _).coord u (R ζ K) = ζ^(f/2) * (basis _).coord u (R 1 K) := by
      unfold R
      rw [wardAbsoluteUnaryCoefficient_coord D g j hL hz hf K.val dirs hDirs U ζ u,
        wardAbsoluteUnaryCoefficient_coord D g j hL hz hf K.val dirs hDirs U 1 u, one_pow, one_mul]
    simp only [hRow, ← Finset.mul_sum]
    rw [rootedUnary_coord_eq_subsetSum D g j hL hz hf β dirs hDirs U u h0]
    change (basis _).coord u (gmt20NativeLogInsertion 1
      (partialWick C (substitute (rescaleEven ζ X))) - rescaleEven ζ X) = _
    rw [hScale, logInsertion_one, map_smul, map_smul, Algebra.algebraMap_eq_smul_one]
    simp only [map_sub, map_smul, smul_eq_mul, h0, mul_zero, sub_zero]
    ring

end TiltedIsing.Impl.RG.Weak51.WardMerger

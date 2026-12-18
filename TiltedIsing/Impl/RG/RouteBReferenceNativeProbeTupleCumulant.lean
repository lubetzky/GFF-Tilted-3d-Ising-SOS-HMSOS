-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbePinned
public import TiltedIsing.Impl.Reference.PositionTorusWickTupleReadout
import TiltedIsing.Impl.RG.FirstSourcesRepeatedInputs
import all TiltedIsing.Impl.Reference.ReceivingContractions
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout

/-! # Exact reconstruction of a divided native diagonal tuple -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The probe of the untrimmed subset sum is the exact finite native
cumulant of the field-divided tuple. Each incoming divisor acts in the
degree of its own vertex, including a marked vertex in slot zero. -/
theorem routeB_nativeOutgoingProbe_tuple_eq_dividedCumulant_of_finite
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] (d : Fin (r+1) → ℂ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := nativeOutgoingProbe D g w L (j+1)
    let row (K : NativePositionRetainedSubset f β) (v : Fin (r+1) → ℂ) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U v 1
    let input l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    (∀ K, IsFiniteMeasure (row K (fun _ => 1)).variation) →
    (∑ K, read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) (row K d))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
        (Matrix.diagonal (nativeReceivingCovariance D g L j))
        (fun l => splitAlg (substitute (rescaleEven (d l) (input l)))))) := by
  classical
  intro D c T a read row input hFinite
  let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
  let J (l : Fin (r+1)) := splitAlg (substitute (input l))
  let scale := ∏ l, (d l)^(f l/2)
  have hHomogeneous (l : Fin (r+1)) : rescaleEven (d l) (input l) = (d l)^(f l/2) • input l := by
    apply (basis (irDim c L)).ext_elem
    intro u
    rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply, coord_rescaleEven, map_smul]
    by_cases hu : u.card = f l
    · simp only [hu, smul_eq_mul]
    · have h := nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a
        (β l) (dirs l) (U l) hu
      change (basis _).coord u (input l) = 0 at h
      simp only [h, mul_zero, smul_zero]
  have hC :
      gaussianCovarianceJointCumulant C
          (fun l => splitAlg (substitute (rescaleEven (d l) (input l)))) =
        scale • gaussianCovarianceJointCumulant C J := by
    simp_rw [hHomogeneous, map_smul, ← firstSourceCumulantMultilinear_gaussian]
    exact (firstSourceCumulantMultilinear (externalCovarianceFunctional C)).map_smul_univ _ J
  rw [hC, map_smul, map_smul]
  by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
  · obtain ⟨hNonempty, hNeutral, hProbe⟩ := routeB_nativeDiagonalProbe_eq_neutralCoord c L T (0,0) w hn
    let p := irEquiv c L (⟨(0,0),hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    let k : ℂ := (nativeDivisor D g (j+1))⁻¹ *
      ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1))
    have hRead : read = k • (basis _).coord u := by
      change (nativeDivisor D g (j+1))⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [hProbe, smul_smul]
    have hOne : (basis (irDim c L)).coord u 1 = 0 := by
      rw [show (1 : Alg (irDim c L)) = algebraMap ℂ _ 1 by simp, coord_algebraMap_of_nonempty hNonempty]
    have hRaw := selectedPositionTorusConnectedTuple_coord_eq_cumulant P i g j hz hL
      hf β dirs hDirs keep U u hOne hNeutral
    let F (K : NativePositionRetainedSubset f β) :=
      (basis _).coord u (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs)
        (row K (fun _ => 1)))
    have hSum : ∑ K, F K = (r.factorial : ℂ)⁻¹ * (basis _).coord u
        (phiEmbed (gaussianCovarianceJointCumulant C J)) := by
      rw [← hRaw, ← (nativePositionRetainedSubsetSlotsEquiv hf β).sum_comp F]
      rfl
    have hRow (K : NativePositionRetainedSubset f β) :
        (basis _).coord u
          (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) (row K d)) = scale * F K := by
      letI : IsFiniteMeasure (row K (fun _ => 1)).variation := hFinite K
      have h := K.coefficient_eq_smul_unit (nativePositionShellGeometryT D g j L) 0 dirs keep U d 1
      change row K d = (1 * scale) • row K (fun _ => 1) at h
      rw [h, one_mul,
        nativeSuccessorPairedJetWord_coord_smul c L T a K.colors (K.directions dirs) u
          hNeutral (row K (fun _ => 1)) scale]
    simp only [hRead, LinearMap.smul_apply, smul_eq_mul, hRow, ← Finset.mul_sum, hSum]
    ring
  · have hRead : read = 0 := by
      change (nativeDivisor D g (j+1))⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [nativeSourceProbe, dite_eq_right hn, smul_zero]
    simp [hRead]

end TiltedIsing.Impl.Reference.Packet7R1

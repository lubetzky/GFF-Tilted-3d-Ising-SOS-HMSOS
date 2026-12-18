-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeSeries
public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeTupleCumulant
import TiltedIsing.Impl.Reference.PositionTorusUnaryReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions

/-! # The outgoing probe of a proper unary contraction -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The signed proper unary subsets of an incoming word give its native
self-contraction on the outgoing density probe. The incoming divisor is
applied in the total degree before any pair is contracted. -/
theorem routeB_nativeOutgoingProbe_unary_eq_self_of_finite
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L))]
    {m : ℕ} {f src : Fin 1 → ℕ} (hf : ∀ l, Even (f l)) (hpos : ∀ l, 0 < f l)
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation] :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := nativeOutgoingProbe D g w L (j+1)
    let row (K : NativePositionRetainedSubset f β) (d : ℂ) :=
      K.coefficient (nativePositionShellGeometryT D g j L) 0 dirs keep U (fun _ => d) 1
    let input := nativeSuccessorPairedJetWord c L T a (β 0) (dirs 0) (U 0)
    (∀ K, IsFiniteMeasure (row K 1).variation) →
    (∑ K : {K : NativePositionRetainedSubset f β // 0 < K.pairs},
      read (nativeSuccessorPairedJetWord c L T a K.val.colors (K.val.directions dirs)
        (row K.val (nativeDivisor D g j)⁻¹))) =
      read (nativeSelfContraction D g L j input) := by
  classical
  intro D c T a read row input hFinite
  let d := (nativeDivisor D g j)⁻¹
  let F (K : NativePositionRetainedSubset f β) :=
    read (nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) (row K d))
  have hAll := routeB_nativeOutgoingProbe_tuple_eq_dividedCumulant_of_finite
    P i g w j hz hL hf β dirs hDirs keep U (fun _ => d) hFinite
  have hWick : (∑ K, F K) =
      read (partialWick (nativeReceivingCovariance D g L j) (substitute (rescaleEven d input))) := by
    let C := nativeReceivingCovariance D g L j
    have hUpdate : phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun _ : Fin 1 => splitAlg (substitute (rescaleEven d input)))) =
        partialWick C (substitute (rescaleEven d input)) := by
      rw [gaussianCovarianceJointCumulant, gaussianJointCumulant_singleton,
        externalCovarianceFunctional_doubled]
      exact (LinearMap.congr_fun (partialWick_eq_external C) _).symm
    let J (l : Fin 1) := splitAlg (substitute (rescaleEven d
      (nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l))))
    have hJ : J = fun _ : Fin 1 => splitAlg (substitute (rescaleEven d input)) := by
      funext l
      rw [Fin.eq_zero l]
    change (∑ K, F K) = (Nat.factorial 0 : ℂ)⁻¹ *
      read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C) J)) at hAll
    rw [hJ, hUpdate] at hAll
    simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul] using hAll
  by_cases hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L
  · obtain ⟨_, hNeutral, hProbe⟩ :=
      routeB_nativeDiagonalProbe_eq_neutralCoord c L T (0,0) w hn
    let p := irEquiv c L (⟨(0,0), hn⟩, w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    let k : ℂ := (nativeDivisor D g (j+1))⁻¹ *
      ((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1))
    have hRead : read = k • (basis _).coord u := by
      change (nativeDivisor D g (j+1))⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [hProbe, smul_smul]
    let K₀ : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs} :=
      ⟨nativePositionFullRetainedSubset hf hpos β, by
        rw [nativePositionFullRetainedSubset_pairs]
        exact lt_irrefl 0⟩
    have hCarry : (∑ K : {K : NativePositionRetainedSubset f β // ¬ 0 < K.pairs}, F K.val) =
        read (rescaleEven d input) := by
      rw [Fintype.sum_eq_single K₀]
      · let : IsFiniteMeasure (row K₀.val 1).variation := hFinite _
        have hScale := K₀.val.coefficient_eq_smul_unit (nativePositionShellGeometryT D g j L)
          0 dirs keep U (fun _ => d) 1
        change row K₀.val d = (1 * ∏ l : Fin 1, d ^ (f l / 2)) • row K₀.val 1 at hScale
        rw [one_mul, Fin.prod_univ_one] at hScale
        have hCoord := selectedPositionTorusFullSubset_coord_eq_input
          P i g j hz hL hf β dirs hDirs keep U u K₀.val (nativePositionFullRetainedSubset_pairs hf hpos β)
          hNeutral
        change (basis _).coord u (nativeSuccessorPairedJetWord c L T a K₀.val.colors
          (K₀.val.directions dirs) (row K₀.val 1)) = (basis _).coord u input at hCoord
        unfold F
        rw [hRead, hScale]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [nativeSuccessorPairedJetWord_coord_smul c L T a K₀.val.colors
          (K₀.val.directions dirs) u hNeutral (row K₀.val 1), hCoord, coord_rescaleEven]
        by_cases hu : u.card = f 0
        · rw [hu]
        · rw [show (basis _).coord u input = 0 from
            nativeSuccessorPairedJetWord_coord_eq_zero_of_card_ne c L T a (β 0) (dirs 0) (U 0) hu]
          simp
      · intro K hK
        refine absurd (Subtype.ext (NativePositionRetainedSubset.eq_of_slots_eq (funext fun l => ?_))) hK
        exact K.val.slots_eq_univ_of_pairs_eq_zero (Nat.eq_zero_of_not_pos K.property) l
    have hSelf := routeB_nativeOutgoingDiagonal_zero_eq_carry_add_self D g w L j input
    change read (partialWick (nativeReceivingCovariance D g L j) (substitute (rescaleEven d input))) =
      _ at hSelf
    rw [← nativeOutgoingProbe_rescale D g w L j input] at hSelf
    change (∑ K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}, F K.val) = _
    have hSplit := Fintype.sum_subtype_add_sum_subtype
      (fun K : NativePositionRetainedSubset f β => 0 < K.pairs) F
    rw [hCarry, hWick, hSelf] at hSplit
    exact add_right_cancel (hSplit.trans (add_comm _ _))
  · have hRead : read = 0 := by
      change (nativeDivisor D g (j+1))⁻¹ • nativeSourceProbe c L (0,0) w w = _
      rw [nativeSourceProbe, dite_eq_right hn, smul_zero]
    simp [hRead]

end TiltedIsing.Impl.Reference.Packet7R1

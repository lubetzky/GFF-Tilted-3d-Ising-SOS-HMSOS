-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeContactSuccessor
import TiltedIsing.Impl.Reference.W4NativeCalibratedTransfer
import TiltedIsing.Impl.Reference.W4ActualMarkedSymmetry
import TiltedIsing.Impl.Reference.NativeInitialSymmetry
import TiltedIsing.Impl.Reference.NativeColumnSymmetry
import TiltedIsing.Impl.Reference.ReceivingParity

/-! # Symmetries of the actual native insertion at every receiving depth -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem routeB_nativeInsertion_eigen
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (Φ : Alg (irDim (packet7InitialRadius D) L) →ₗ[ℂ] Alg (irDim (packet7InitialRadius D) L))
    (μ : ℂ) (hT : ∀ j x, Φ (nativeReceivingTransfer D g L j x) =
      nativeReceivingTransfer D g L j (Φ x))
    (h₀ : Φ (nativeCalibratedInsertion D g w L 0) = μ • nativeCalibratedInsertion D g w L 0) :
    ∀ j, Φ (nativeCalibratedInsertion D g w L j) = μ • nativeCalibratedInsertion D g w L j := by
  intro j
  induction j with
  | zero => exact h₀
  | succ j ih =>
    rw [← nativeReceivingTransfer_calibratedInsertion D g w L j, hT, ih, map_smul]

/-- The input stays even and translation invariant under the
selected native recursion, uniformly in the receiving depth. -/
theorem routeB_selectedNativeInsertion_even_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L → ∀ (j : ℕ) (T : ℝ),
        let x := nativeCalibratedInsertion D g w L j
        parityMap _ x = x ∧ ∀ z, nativeOrdinaryTranslate c L T z x = x := by
  obtain ⟨d, hd, hT⟩ := selectedReceivingTransfer_translate P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide j T x
  refine ⟨parityMap_nativeCalibratedInsertion D g w L j, fun z => ?_⟩
  let Φ := (nativeOrdinaryTranslate c L T z).toLinearMap
  have h₀ : Φ (nativeCalibratedInsertion D g w L 0) =
      nativeCalibratedInsertion D g w L 0 :=
    (nativeW4CalibratedInsertion_even_translate D g w hL T).2 z
  have h := routeB_nativeInsertion_eigen D g w L Φ 1
    (fun k Z => hT i g hg L hL hSide k T z Z) (by simpa only [one_smul] using h₀) j
  simpa only [Φ, AlgHom.toLinearMap_apply, one_smul, x] using h

/-- The signed native insertion is neutral in the two charge sectors. -/
theorem routeB_nativeCalibratedInsertion_charge (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    nativeChargeMap (packet7InitialRadius D) L (nativeCalibratedInsertion D g w L j) =
      nativeCalibratedInsertion D g w L j := by
  let c := packet7InitialRadius D
  have hTransfer (k : ℕ) (x : Alg (irDim c L)) :
      nativeChargeMap c L (nativeReceivingTransfer D g L k x) =
        nativeReceivingTransfer D g L k (nativeChargeMap c L x) :=
    nativeChargeMap_sourceTransfer (packet7C3Parameters D) packet7C3UVProfile c
      packet7Gaussian g k L x
  induction j with
  | zero =>
    simp only [nativeCalibratedInsertion, map_smul]
    rw [nativeChargeMap_sourcePotential_zero]
  | succ j ih =>
    rw [← nativeReceivingTransfer_calibratedInsertion D g w L j, hTransfer, ih]

/-- The outgoing contact subtraction preserves the neutrality of
the actual native transfer. -/
theorem routeB_nativeCalibratedRemainder_charge (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (L : ℝ) (j : ℕ) :
    let c := packet7InitialRadius D
    let y := nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j)
    nativeChargeMap c L y = y := by
  intro c y
  let z := nativeFiniteDensity D g w L (j+1) • nativeSourceUnit D g w L (j+1)
  have hy : y + z = nativeCalibratedInsertion D g w L (j+1) :=
    routeB_nativeCalibratedInsertion_succ_eq_remainder_add_contact D g w j L
  have h : y = nativeCalibratedInsertion D g w L (j+1) - z := eq_sub_of_add_eq hy
  rw [h, map_sub, routeB_nativeCalibratedInsertion_charge]
  have hz : nativeChargeMap c L z = z := by
    dsimp only [z]
    rw [map_smul, nativeChargeMap_sourceUnit]
  rw [hz]

/-- The centered successor of each calibrated insertion carries
the quarter-turn eigenvalue for its own source chirality. -/
theorem routeB_selectedNativeCalibratedRemainder_quarterTurn
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ (w : ℤˣ) (L : ℝ) (hL : 0 < L), 1 ≤ (c/2)*L →
        ∀ {H : Alg (irDim c L)},
        NativeUVInteractionLimit (packet7C3Parameters D) packet7C3UVProfile packet7Gaussian
          g c L w H → ∀ j : ℕ,
        let y := nativeReceivingRemainder D g w L j (nativeCalibratedInsertion D g w L j)
        packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL y =
          (Complex.I * ((w : ℤ) : ℂ)) • y := by
  obtain ⟨d, hd, hTurn⟩ := selectedNativeReceivingTransfer_quarterTurn P
  refine ⟨d, hd, ?_⟩
  intro i g hg D c w L hL hSide H hUV j y
  let Φ := (packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL).toLinearMap
  let ω := Complex.I * ((w : ℤ) : ℂ)
  have h₀ : Φ (nativeCalibratedInsertion D g w L 0) = ω • nativeCalibratedInsertion D g w L 0 := by
    simp only [Φ, AlgHom.toLinearMap_apply, nativeCalibratedInsertion, map_smul]
    rw [quarterTurn_sourcePotential_zero_of_uvInteractionLimit _ _ _ _
      (packet7InitialRadius_pos D) hL w hUV, smul_comm _ ω]
  have hT (k : ℕ) (x : Alg (irDim c L)) :
      Φ (nativeReceivingTransfer D g L k x) = nativeReceivingTransfer D g L k (Φ x) :=
    hTurn i g hg L hL hSide k x
  have hUnit (k : ℕ) : Φ (nativeSourceUnit D g w L k) = ω • nativeSourceUnit D g w L k :=
    quarterTurn_sourceUnit D g w hL k
  have hx := routeB_nativeInsertion_eigen D g w L Φ ω hT h₀ j
  exact trimSourceTransfer_eigen (nativeReceivingTransfer D g L)
    (nativeOutgoingProbe D g w L) (nativeSourceUnit D g w L) Φ ω hT hUnit j hx

end TiltedIsing.Impl.Reference.Packet7R1

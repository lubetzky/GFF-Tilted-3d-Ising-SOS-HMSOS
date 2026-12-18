-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellStepReads
public import TiltedIsing.Impl.Reference.NativeLagRows
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import all TiltedIsing.Impl.Reference.NativeSuccessorRooted
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedResummation
import all TiltedIsing.Impl.Reference.ReceivingScalar
import all TiltedIsing.Impl.Reference.PositionSourceLogReadout
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import all TiltedIsing.Impl.Reference.ReceivingParity
import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # The torus shell represents the native one-source transfer of any even input

The source sector of the native torus shell step was identified with the
one-source potential at the next depth (`selectedPositionTorusShellRows_succ_maskedReads`).
Its proof uses the source potential only through its parity and its translation
neutrality. Here the same identification is stated for an arbitrary parity-even,
translation-invariant input `x`: if the incoming source words represent `x` on the
receiving mask, the outgoing source rows represent `nativeReceivingTransfer D g L j x`.
This is the representation identity (ii) for the transfer, which applies to the
trimmed iterates of a unit seed. -/

public section

open Filter PowerSeries
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

attribute [local instance] receivingNormedRing

/-- The native transfer, written as the marked logarithm on the receiving covariance. -/
theorem nativeReceivingTransfer_apply (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L)) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)
    nativeReceivingTransfer D g L j x =
      gmt20NativeLogInsertion (partialWick C (expTrunc X)) (partialWick C (expTrunc X * J)) := by
  intro c P V X C J
  simp only [nativeReceivingTransfer, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply, C, X, J, V, P, c,
    nativeReceivingCovariance, nativeDivisor, nativeStepRatio]

/-! ### Parity and support of the transfer -/

theorem parityMap_nativeReceivingTransfer (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    {x : Alg (irDim (packet7InitialRadius D) L)} (hx : parityMap _ x = x) :
    parityMap _ (nativeReceivingTransfer D g L j x) = nativeReceivingTransfer D g L j x := by
  rw [nativeReceivingTransfer_apply]
  have he := parityMap_nativeShellExponent (packet7C3Parameters D) (packet7InitialRadius D) L
    (nativeStepRatio D g j)
    (parityMap_gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j L)
  have hw := parityMap_expTrunc he
  apply parityMap_nativeLogInsertion
  · rw [parityMap_partialWick, hw]
  · rw [parityMap_partialWick, map_mul, hw]
    unfold substitute
    rw [parityMap_exteriorMap, parityMap_rescaleEven, hx]

theorem scalarPart_nativeReceivingTransfer (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L)) :
    scalarPart (nativeReceivingTransfer D g L j x) = 0 := by
  rw [nativeReceivingTransfer_apply]
  exact scalarPart_gmt20NativeLogInsertion _ _

theorem coord_nativeReceivingTransfer_eq_zero_of_not_all_phi (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ) (x : Alg (irDim (packet7InitialRadius D) L))
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (hu : ¬ ∀ l ∈ u, InPhiBlock l) :
    (basis _).coord u (nativeReceivingTransfer D g L j x) = 0 := by
  refine coord_eq_zero_of_phiProjection_fixed _ ?_ u hu
  rw [nativeReceivingTransfer_apply, phiProjection_logInsertion, phiProjection_partialWick,
    phiProjection_partialWick]

/-- On the selected disc, the native transfer commutes with every retained translation. -/
theorem selectedReceivingTransfer_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (T : ℝ) (z : ℝ × ℝ) (x : Alg (irDim c L)),
        nativeOrdinaryTranslate c L T z (nativeReceivingTransfer D g L j x) =
          nativeReceivingTransfer D g L j (nativeOrdinaryTranslate c L T z x) := by
  obtain ⟨d, hd, H⟩ := selectedOrdinaryInput_translate M
  refine ⟨d, hd, ?_⟩
  intro i g hg D c L hL hSide j T z x
  have hX := H i g hg L hL hSide j (nativeStepRatio D g j) T z
  rw [nativeReceivingTransfer_apply, nativeReceivingTransfer_apply]
  rw [translate_logInsertion, translate_partialWick, translate_partialWick, map_mul,
    translate_expTrunc_substitute, hX, translate_substitute, translate_rescale]

/-- On the selected disc, the transfer of a translation-invariant input vanishes on every
field-block set with a nontrivial retained translation character. -/
theorem selectedReceivingTransfer_coord_eq_zero_of_nonneutral
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      ∀ (L : ℝ), 0 < L → 1 ≤ (c/2)*L → ∀ (j : ℕ) (T : ℝ) (x : Alg (irDim c L)),
        (∀ z, nativeOrdinaryTranslate c L T z x = x) →
        ∀ u : Finset (Fin (4*irDim c L)), (∀ l ∈ u, InPhiBlock l) →
        (¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
        (basis _).coord u (nativeReceivingTransfer D g L j x) = 0 := by
  obtain ⟨d, hd, H⟩ := selectedReceivingTransfer_translate M
  refine ⟨d, hd, ?_⟩
  intro i g hg D c L hL hSide j T x hx u hPhi hNeutral
  by_contra h
  exact hNeutral (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T _
    (fun z => by rw [H i g hg L hL hSide j T z x, hx z]) u hPhi h)

/-! ### Order-by-order reads for an even input -/

theorem nativeMarkedOrder_hasSum_of_maskedRows_of_even
    {I H : Type}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j n : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L)) (hx : parityMap _ x = x) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := x
    let div := rescaleEven (m := irDim c L) (nativeDivisor D g j)⁻¹
    let Q := nativeReceivingLowModeProjection c L j
    let C := nativeReceivingCovariance D g L j
    let b := basis (irDim c L)
    ∀ (Y : I → Alg (irDim c L)) (Z : H → Alg (irDim c L)),
      (∀ u, Summable (fun i => ‖b.coord u (Q (Y i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Y i))) (b.coord u (Q A))) →
      (∀ u, Summable (fun i => ‖b.coord u (Q (Z i))‖)) →
      (∀ u, HasSum (fun i => b.coord u (Q (Z i))) (b.coord u (Q S))) →
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
        HasSum (fun p : H × (Fin n → I) => (n.factorial : ℂ)⁻¹ *
          read (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
            (fun i => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2) i))))))
          (read (coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))))) := by
  intro c P V A S div Q C b Y Z hYs hY hZs hZ read hRead
  let Slot : Fin (n+1) → Type := Fin.cases H (fun _ => I)
  let Rows : ∀ i, Slot i → Alg (irDim c L) :=
    Fin.cases (motive := fun i => Slot i → Alg (irDim c L)) (div ∘ Q ∘ Z) (fun _ => Q ∘ Y)
  let End : Fin (n+1) → Alg (irDim c L) := Fin.cons (div (Q S)) (fun _ => Q A)
  let F := centeredCumulantTest (Matrix.diagonal C) (n := n+1) read
  have hh (u) (X : Alg (irDim c L)) : b.coord u (div X) =
      (nativeDivisor D g j)⁻¹ ^ (u.card/2) * b.coord u X := coord_rescaleEven _ _ _
  have hRs (i u) : Summable (fun k => ‖b.coord u (Rows i k)‖) := by
    refine Fin.cases (motive := fun i => Summable (fun k => ‖b.coord u (Rows i k)‖))
      ?_ (fun _ => hYs u) i
    change Summable (fun k => ‖b.coord u (div (Q (Z k)))‖)
    simpa only [hh, norm_mul] using (hZs u).mul_left (‖(nativeDivisor D g j)⁻¹ ^ (u.card/2)‖)
  have hR (i u) : HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)) := by
    refine Fin.cases (motive := fun i => HasSum (fun k => b.coord u (Rows i k)) (b.coord u (End i)))
      ?_ (fun _ => hY u) i
    change HasSum (fun k => b.coord u (div (Q (Z k)))) (b.coord u (div (Q S)))
    simpa only [hh] using (hZ u).mul_left ((nativeDivisor D g j)⁻¹ ^ (u.card/2))
  have hsum := (Fin.consEquiv Slot).hasSum_iff.mpr
    ((hasSum_basis_multilinear_of_slotCoordinates b F Rows End hRs hR).mul_left ((n.factorial : ℂ)⁻¹))
  have hDiv (X : Alg (irDim c L)) : Q (div X) = div (Q X) :=
    torus_rescale _ _ _
  have hSub (X : Alg (irDim c L)) : Q (substitute X) = substitute (Q X) :=
    torus_substitute_of_mode (fun k => if k ∈ lowShellModes c L j then 1 else 0) X
  have hId (X : Alg (irDim c L)) : Q (Q X) = Q X := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro i
    split_ifs <;> norm_num
  have hF (X X' : Fin (n+1) → Alg (irDim c L)) (h : ∀ i, Q (X i) = Q (X' i)) :
      F X = F X' := by
    have hc := nativeReceivingCumulant_projected_eq_of_mask D g L j
      (fun i => substitute (X i)) (fun i => substitute (X' i)) (fun i => by rw [hSub, hSub, h])
    have hc' := congrArg read hc
    change read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => splitAlg (substitute (X i)))))) =
      read (Q (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i => splitAlg (substitute (X' i)))))) at hc'
    rw [hRead, hRead] at hc'
    simpa only [F, centeredCumulantTest_apply] using hc'

  let End' : Fin (n+1) → Alg (irDim c L) := Fin.cons (div S) (fun _ => A)
  have hEnd : F End = F End' := by
    apply hF
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Q (div (Q S)) = Q (div S)
      rw [hDiv, hDiv, hId]
    · exact hId A
  rw [hEnd] at hsum
  have hCoeff := coeff_nativeReceiving_markedStepLogSeries_eq_rootedCumulant D g L j S n
    hx
  change coeff n (markedStepLogSeries (partialWick C) (substitute A) (substitute (div S))) =
    phiEmbed ((n.factorial : ℂ)⁻¹ • gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)))) at hCoeff
  rw [hCoeff, map_smul, map_smul, smul_eq_mul]
  have hEndEval (i : Fin (n+1)) : splitAlg (substitute (End' i)) =
      Fin.cons (α := fun _ => GaussianExternalAlgebra (irDim c L) (irDim c L))
          (splitAlg (substitute (div S))) (fun _ : Fin n => splitAlg (substitute A)) i :=
    Fin.cases rfl (fun _ => rfl) i
  simp only [F, centeredCumulantTest_apply, hEndEval] at hsum
  refine hsum.congr_fun fun p => ?_
  have hp : F (fun i => Rows i ((Fin.consEquiv Slot) p i)) =
      F (Fin.cons (α := fun _ => Alg (irDim c L)) (div (Z p.1)) (Y ∘ p.2)) := by
    apply hF
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Q (div (Q (Z p.1))) = Q (div (Z p.1))
      rw [hDiv, hDiv, hId]
    · exact hId (Y (p.2 k))
  exact congrArg (((n.factorial : ℂ)⁻¹) * ·)
    (by simpa only [F, centeredCumulantTest_apply] using hp.symm)

theorem nativePositionSourceCumulantRead_hasSum_of_even
    {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : NativePositionWords labels) (r : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L)) (hx : parityMap _ x = x) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L)
    let S := x
    let Q := nativeReceivingLowModeProjection c L j
    let b := basis (irDim c L)
    let a : ℂ := (Real.sqrt ((c/2)^3 * P.sqrtDisc) : ℂ)⁻¹
    let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
    let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
    (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q A))) →
    (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
    (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q S))) →
    ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ X, read (Q X) = read X) →
      HasSum (fun p : NativePositionShellTuple I 1 r =>
          nativePositionTupleCumulantRead labels D g j L U 1 p read)
        (read (coeff r (markedStepLogSeries (partialWick (nativeReceivingCovariance D g L j))
          (substitute A) (substitute (rescaleEven (nativeDivisor D g j)⁻¹ S))))) := by
  intro c P V A S Q b a Y Z hYs hY hZs hZ read hRead
  have h := nativeMarkedOrder_hasSum_of_maskedRows_of_even (I := I 0) (H := I 1) D g L j r x hx Y Z
    hYs hY hZs hZ read hRead
  let e := (Fin.consEquiv (fun i : Fin (r+1) => I (nativePositionTupleSector 1 i))).symm
  refine ((e.hasSum_iff).mpr h).congr_fun fun p => ?_
  have hIn : (fun k => splitAlg (substitute (nativeSuccessorPairedJetWord c L (c/2*L) a
      (labels.colors _ (p k)) (labels.directions _ (p k)) (U _ (p k))))) =
      fun k => splitAlg (substitute (Fin.cons (α := fun _ => Alg (irDim c L)) (Z (p 0))
        (Y ∘ Fin.tail p) k)) := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  have hDiv : rescaleEven (nativeDivisor D g j)⁻¹ (Z (p 0)) =
      (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0) / 2) • Z (p 0) :=
    rescaleEven_nativeSuccessorPairedJetWord_eq_smul c L (c/2*L) a _ _ _ _
  have hProd : (∏ k : Fin (r+1),
      (if nativePositionTupleSector 1 k = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) ^
        (labels.degree _ (p k) / 2)) =
      (nativeDivisor D g j)⁻¹ ^ (labels.degree 1 (p 0) / 2) := by
    rw [Fin.prod_univ_succ]
    simp [nativePositionTupleSector]
  change nativePositionTupleCumulantRead labels D g j L U 1 p read =
    (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant
      (Matrix.diagonal (nativeReceivingCovariance D g L j)) fun i => splitAlg (substitute
        (Fin.cons (α := fun _ => Alg (irDim c L)) (rescaleEven (nativeDivisor D g j)⁻¹ (Z (p 0)))
          (Y ∘ Fin.tail p) i))))
  rw [hDiv, cumulantRead_cons_smul]
  simp only [nativePositionTupleCumulantRead, hProd]
  rw [hIn]
  simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, one_mul]
  ring

/-- The coordinates of the transfer of any input are the sums over orders of the marked
step-logarithm coefficients, under the scalar vacuum-log summability of the run. -/
theorem nativeTransfer_coord_hasSum_of_vacuumLog
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (x : Alg (irDim (packet7InitialRadius D) L))
    (hUV : ∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0)
    (hIR : ∀ k < j, nativeReceivingVacuum D g L k ≠ 0) :
    let c := packet7InitialRadius D
    let P := packet7C3Parameters D
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let X := substitute (gmt20NativeShellInput P c L (nativeStepRatio D g j) (V j L))
    let C := nativeReceivingCovariance D g L j
    let J := substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)
    let B := markedStepLogSeries (partialWick C) X J
    Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖) →
    ∀ u : Finset (Fin (4 * irDim c L)), u.Nonempty →
      HasSum (fun n => (basis _).coord u (coeff n B))
        ((basis _).coord u (nativeReceivingTransfer D g L j x)) := by
  intro c P V X C J B hVac u hu
  have hW := (nativeOrdinarySuccessor_coord_hasSum_of_vacuumLog D g L j hUV hIR hVac).1
  have hX : scalarPart X = 0 :=
    scalarPart_nativeReceivingExponent_eq_zero_of_vacua D g L j hUV hIR
  have hB : Summable (fun n => ‖coeff n B‖) :=
    summable_norm_markedStepLogSeries_of_vacuumLog (partialWick C) (partialWick_one C) hX J
      (by simpa only [vacuumLogCoefficient_eq_cumulant, stepLogCoefficient_eq_cumulant,
        scalarPart_phiEmbed, map_smul, smul_eq_mul] using hVac)
  have hs := markedStepLog_hasSum_of_summable (partialWick C) (partialWick_one C)
    hX J hW hB u
  rw [nativeReceivingTransfer_apply]
  refine hs.congr_fun fun n => ?_
  change (basis (irDim c L)).coord u (coeff n B) =
    (basis (irDim c L)).coord u (coeff n B -
      algebraMap ℂ (Alg (irDim c L)) (scalarPart (coeff n B)))
  rw [map_sub, coord_algebraMap_of_nonempty hu, sub_zero]

/-! ### The source sector of the torus shell step for an even input -/

/-- **The torus shell represents the transfer.** The source sector of
`selectedPositionTorusShellRows_source_hasSum_sourcePotential` for an arbitrary parity-even
input `x` in place of the source potential: if the incoming source words represent `x` on the
receiving mask, then on every translation-neutral coordinate without scalar part the outgoing
source rows read out to the coordinate of `nativeReceivingTransfer D g L j x`. -/
theorem selectedPositionTorusShellRows_source_hasSum_transfer
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      ∀ (x : Alg (irDim c L)), parityMap _ x = x →
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q x))) →
      ∀ u : Finset (Fin (4*irDim c L)),
      b.coord u 1 = 0 →
      (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
      (∀ Z, b.coord u (Q Z) = b.coord u Z) →
      HasSum (fun l => b.coord u (Q (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (rows 1 l))))
        (b.coord u (nativeReceivingTransfer D g L j x)) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hSector⟩ := selectedPositionTorusShellRows_maskedRead_hasSum.{0} M
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut V X x hx Q b Y Z hUV hIR hVac hYs hY hZs hZ u
    hRead1 hNeutral hMask
  obtain ⟨-, hHas⟩ := hSector i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    hU hE hSmall 1 ρ hρ hOut u hRead1 hNeutral hMask
  have hu : u.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [← basis_empty, coord_basis] at hRead1
    simp at hRead1
  have hSucc := nativeTransfer_coord_hasSum_of_vacuumLog D g L j x hUV hIR hVac u hu
  have hOrd (r : ℕ) := (nativePositionSourceCumulantRead_hasSum_of_even labels D g j L U r x hx
    hYs hY hZs hZ (b.coord u) hMask).tsum_eq
  convert hHas using 1
  rw [Finset.sum_eq_zero fun l _ => by
    rw [show nativePositionKineticContacts _ g (j+1) 1 l = 0 from rfl, mul_zero], sub_zero]
  simp only [ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), inv_one, one_pow, one_mul]
  exact hSucc.tsum_eq.symm.trans (tsum_congr fun r => (hOrd r).symm)

/-- **Receiving reads of the transfer.** Under the hypotheses of
`selectedPositionTorusShellRows_source_hasSum_transfer`, for a parity-even input invariant
under the retained translations, the outgoing source rows of the torus shell have the
receiving readout of `nativeReceivingTransfer D g L j x` under every linear test invariant
under the outgoing projection: the source half of `selectedPositionTorusShellRows_succ_maskedReads`
with `x` in place of the source potential. -/
theorem selectedPositionTorusShellRows_succ_transferReads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (M : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ), ‖g‖ < δ →
      let D := packet7C3SelectedChart M i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))] (κ : ℝ),
        0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
        (U : NativePositionWords labels) (a₀ A : ℝ), 0 < a₀ → 0 < A → a₀ + A/4 ≤ A →
      Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
      (∀ n i k, (labels.directions n i k).length ≤ 2) →
      let T := c/2*L
      let spatial (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂Y.variation
      (∀ n i, spatial n i (U n i) < ⊤) →
      let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let price (n : Fin 2) (i : I n)
          (Y : MeasureTheory.VectorMeasure ((Fin (labels.degree n i) ⊕ Fin n.val) → ℝ × ℝ) ℂ) :=
        nativeJetMass T κ A R R (labels.directions n i) (d n ^ (labels.degree n i/2) • Y)
      (∀ n, (∑' i, price n i (U n i)) < ⊤) →
      ENNReal.ofReal θ * (∑' i, price 0 i (U 0 i)) ≤ 1/2 →
      ∀ (ρ : ℝ), 0 < ρ →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsT_withContacts labels D g j L U
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1) (rows 1) < ⊤ →
      let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
      let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
      ∀ (x : Alg (irDim c L)), parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
      let Q := nativeReceivingLowModeProjection c L j
      let b := basis (irDim c L)
      let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 0 i) (labels.directions 0 i) (U 0 i)
      let Z := fun i : I 1 => nativeSuccessorPairedJetWord c L T a
        (labels.colors 1 i) (labels.directions 1 i) (U 1 i)
      1 ≤ T →
      (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
        packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
      (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
      Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute X) n)‖) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Y i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Y i))) (b.coord v (Q X))) →
      (∀ v, Summable fun i => ‖b.coord v (Q (Z i))‖) →
      (∀ v, HasSum (fun i => b.coord v (Q (Z i))) (b.coord v (Q x))) →
      let Q' := nativeReceivingLowModeProjection c L (j+1)
      ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (rows 1 l))) (read (Q' (nativeReceivingTransfer D g L j x))) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionTorusShellRows_source_hasSum_transfer M
  obtain ⟨δ, hδ, hTr⟩ := selectedReceivingTransfer_coord_eq_zero_of_nonneutral M
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g j hg D c R a hz L hL _ _ _ κ hκ hcap I labels U a₀ A ha₀ hA hRes hGram hRes' hDirs
    T spatial hU d price hE hSmall ρ hρ new rows hOut V X x hx hxT Q b Y Z hSide hUV hIR hVac
    hYs hY hZs hZ Q'
  have hc : 0 < c := packet7Radius_pos D
  have hR : 0 < R := by positivity
  have hFinite (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :
      MeasureTheory.IsFiniteMeasure (rows 1 l).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ (R/2) (R/2) hκ.le hρ (half_pos hR)
      (new.positive 1 l) (new.directions 1 l) (rows 1 l) ((ENNReal.le_tsum l).trans_lt hOut)
  have hWords (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1)
      (u : Finset (Fin (4*irDim c L))) (hu : u = ∅ ∨ (¬ ∀ k ∈ u, InPhiBlock k) ∨
        ¬ ∀ z, (∏ k ∈ u, nativeCenteredRetainedTranslation c L T z k) = 1) :
      b.coord u (nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l)
        (rows 1 l)) = 0 := by
    have := hFinite l
    exact nativeSuccessorPairedJetWord_coord_eq_zero_of_unsupported c L T a u (new.even 1 l)
      (new.positive 1 l) _ _ _ hu
  refine hasSum_succMaskedRead_of_supportedCoordinates c L T hc j _
    (nativeReceivingTransfer D g L j x) hWords ?_ ?_
  · rintro u (rfl | hPhi | hN)
    · exact scalarPart_nativeReceivingTransfer D g L j x
    · exact coord_nativeReceivingTransfer_eq_zero_of_not_all_phi D g L j x u hPhi
    · by_cases hPhi : ∀ k ∈ u, InPhiBlock k
      · exact hTr i g hg L hL hSide j T x hxT u hPhi hN
      · exact coord_nativeReceivingTransfer_eq_zero_of_not_all_phi D g L j x u hPhi
  · intro u hRead1 hNeutral hMask
    exact hStep i g j hz hL κ hκ hcap labels U a₀ A ha₀ hA hRes hGram hRes' hDirs hU hE hSmall
      ρ hρ hOut x hx hUV hIR hVac hYs hY hZs hZ u hRead1 hNeutral hMask

end TiltedIsing.Impl.Reference.Packet7R1

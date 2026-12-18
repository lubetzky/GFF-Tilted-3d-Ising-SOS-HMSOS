-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeTwoSource
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferWord
import all TiltedIsing.Impl.Reference.PositionTargetSupport
import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.ReceivingParity
import all TiltedIsing.Impl.Reference.SelectedCenteredResponse

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem map_inverseWeight_of_fixed {m : ℕ} (A : Alg m →ₐ[ℂ] Alg m) (W : Alg m)
    (hW : A W = W) : A (inverseWeight W) = inverseWeight W := by
  simp only [inverseWeight, map_smul, map_sum, map_pow, map_sub, map_one, hW]

private noncomputable def birthMoment {m : ℕ} (C : Fin m → ℂ) (B : Alg m) :
    Alg m →ₗ[ℂ] Alg m :=
  (normalizedWeightInsertion (partialWick C B)).comp
    ((partialWick C).comp (LinearMap.mulLeft ℂ B))

private noncomputable def centeredBirthMoment {m : ℕ} (C : Fin m → ℂ) (B x y : Alg m) : Alg m :=
  let M := birthMoment C B
  let N := M (x*y) - M x * M y
  N - algebraMap ℂ (Alg m) (scalarPart N)

private theorem pairStep_birth_eq_centeredBirthMoment
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (j : ℕ)
    (X Y : Alg (irDim (packet7InitialRadius D) L)) :
    let d := (nativeDivisor D g j)⁻¹
    (nativeReceivingPairStep D g L j Y (X, 0)).2 =
      centeredBirthMoment (nativeReceivingCovariance D g L j) (nativeReceivingWeight D g L j)
        (substitute (rescaleEven d X)) (substitute (rescaleEven d Y)) := by
  dsimp only [centeredBirthMoment, birthMoment]
  simp only [nativeReceivingPairStep, nativeReceivingMixed, mixedLogInsertionLinear,
    LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.prod_apply, Function.prod_apply,
    LinearMap.coprod_apply, LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, map_zero, add_zero, Algebra.linearMap_apply]

private theorem birthMoment_commutes {m : ℕ} (C : Fin m → ℂ) (B : Alg m)
    (A : Alg m →ₐ[ℂ] Alg m) (hB : A B = B)
    (hC : ∀ Z, A (partialWick C Z) = partialWick C (A Z)) (Z : Alg m) :
    A (birthMoment C B Z) = birthMoment C B (A Z) := by
  have hInv := map_inverseWeight_of_fixed A (partialWick C B) (by rw [hC, hB])
  simp only [birthMoment, LinearMap.comp_apply, normalizedWeightInsertion, LinearMap.mulLeft_apply,
    map_mul, hInv, hC, hB]

private theorem centeredBirthMoment_fixed_of_characters {m : ℕ}
    (C : Fin m → ℂ) (B x y : Alg m) (A : Alg m →ₐ[ℂ] Alg m)
    (hB : A B = B) (hC : ∀ Z, A (partialWick C Z) = partialWick C (A Z))
    {a b : ℂ} (hx : A x = a • x) (hy : A y = b • y) (hab : a*b = 1) :
    A (centeredBirthMoment C B x y) = centeredBirthMoment C B x y := by
  have hM := birthMoment_commutes C B A hB hC
  simp only [centeredBirthMoment, map_sub, map_mul, AlgHom.commutes, hM, hx, hy, map_smul,
    smul_mul_smul_comm, hab, one_smul]

private theorem centeredBirthMoment_phiProjection {m : ℕ} (C : Fin m → ℂ) (B x y : Alg m) :
    phiProjection m (centeredBirthMoment C B x y) = centeredBirthMoment C B x y := by
  have hInv := map_inverseWeight_of_fixed (phiProjection m) (partialWick C B)
    (phiProjection_partialWick C B)
  have hM (Z : Alg m) : phiProjection m (birthMoment C B Z) = birthMoment C B Z := by
    simp only [birthMoment, LinearMap.comp_apply, normalizedWeightInsertion, LinearMap.mulLeft_apply,
      map_mul, hInv, phiProjection_partialWick]
  simp only [centeredBirthMoment, map_sub, map_mul, AlgHom.commutes, hM]

private theorem parityMap_birthPrepared {m : ℕ} (d : ℂ) (X : Alg m)
    (hx : parityMap _ X = X) :
    parityMap _ (substitute (rescaleEven d X)) = substitute (rescaleEven d X) := by
  have h := Packet7R1.parityMap_exteriorMap (M := Gen m) (N := Gen m) shiftGen (rescaleEven d X)
  change parityMap _ (substitute (rescaleEven d X)) = substitute (parityMap _ (rescaleEven d X)) at h
  exact h.trans (congrArg substitute ((parityMap_rescaleEven d X).trans (congrArg (rescaleEven d) hx)))

/-- A centered mixed birth on opposite transfers is even, neutral and
supported on the retained field block. -/
theorem selectedEarlierJoinBirth_symmetry
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (L : ℝ), 0 < L →
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    1 ≤ T →
    ∀ (X Y : Alg (irDim c L)) (q : Fin 2 → ℤ × ℤ),
      parityMap _ X = X → parityMap _ Y = Y →
      (∀ z, nativeOrdinaryTranslate c L T z X = finiteWindowTransferCharacter T z (q 0) • X) →
      (∀ z, nativeOrdinaryTranslate c L T z Y = finiteWindowTransferCharacter T z (q 1) • Y) →
      (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
      let J := (nativeReceivingPairStep D g L j Y (X, 0)).2
      parityMap _ J = J ∧ (∀ z, nativeOrdinaryTranslate c L T z J = J) ∧
      ∀ u, (¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
        ∏ l, finiteWindowTransferCharacter T z (q l)) → (basis _).coord u J = 0 := by
  obtain ⟨δ, hδ, hOrd⟩ := selectedOrdinaryInput_translate P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg j L hL D c T hSide X Y q hXe hYe hX hY hq J
  let C := nativeReceivingCovariance D g L j
  let B := nativeReceivingWeight D g L j
  let d := (nativeDivisor D g j)⁻¹
  let x := substitute (rescaleEven d X)
  let y := substitute (rescaleEven d Y)
  have hJ : J = centeredBirthMoment C B x y := pairStep_birth_eq_centeredBirthMoment D g L j X Y
  have hPhi : phiProjection (irDim c L) J = J := by
    rw [hJ]
    exact centeredBirthMoment_phiProjection C B x y
  have hParity : parityMap _ J = J := by
    rw [hJ]
    exact centeredBirthMoment_fixed_of_characters C B x y (parityMap (Gen (irDim c L)))
      (nativeReceivingWeight_parity D g L j) (parityMap_partialWick C)
      (by simpa only [one_smul] using parityMap_birthPrepared d X hXe)
      (by simpa only [one_smul] using parityMap_birthPrepared d Y hYe) (mul_one (1 : ℂ))
  have hNeutral z : nativeOrdinaryTranslate c L T z J = J := by
    let A := nativeOrdinaryTranslate c L T z
    have hB : A B = B := by
      rw [show B = expTrunc (substitute (gmt20NativeShellInput (packet7C3Parameters D) c L
        (nativeStepRatio D g j) (gmt20NativePotential (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g j L))) from rfl]
      exact (translate_expTrunc_substitute c L T z _).trans
        (congrArg (fun Z => expTrunc (substitute Z))
          (hOrd i g hg L hL hSide j (nativeStepRatio D g j) T z))
    let a := finiteWindowTransferCharacter T z (q 0)
    let b := finiteWindowTransferCharacter T z (q 1)
    have hab : a*b = 1 := by simpa only [a, b, Fin.prod_univ_two] using hq z
    have hx : A x = a • x := by
      dsimp only [A, x]
      rw [translate_substitute, translate_rescale, hX, map_smul, map_smul]
    have hy : A y = b • y := by
      dsimp only [A, y]
      rw [translate_substitute, translate_rescale, hY, map_smul, map_smul]
    exact (congrArg A hJ).trans
      ((centeredBirthMoment_fixed_of_characters C B x y A hB
        (translate_partialWick c L T z C) hx hy hab).trans hJ.symm)
  refine ⟨hParity, hNeutral, fun u hBad => ?_⟩
  by_cases hu : ∀ l ∈ u, InPhiBlock l
  · by_contra hn
    exact hBad (fun z => (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T J hNeutral u hu hn z).trans
      (hq z).symm)
  · exact coord_eq_zero_of_phiProjection_fixed J hPhi u hu

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

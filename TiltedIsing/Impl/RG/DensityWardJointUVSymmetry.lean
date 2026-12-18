-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardJointTransferSeed
public import TiltedIsing.Impl.RG.DensityWardSingletonTranslation
import all TiltedIsing.Impl.RG.DensityTransferEarlierJoinBirthTrack

public section

open Filter MeasureTheory Metric Set
open scoped Topology BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem wardJointUV_even_and_neutral_of_centeredLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hPos : 0 < L)
    (w₁ w₂ : ℤˣ) (n : ℤ × ℤ) (H : Alg (irDim (packet7InitialRadius D) L))
    (hParity : parityMap _ H = H)
    (hCenters : ∀ u, Tendsto (fun N : ℤ =>
      let m := nativeUVJointDensityMode D g L N w₁ w₂ (-n) n
      (basis _).coord u (m - algebraMap ℂ _ (scalarPart m))) atTop (𝓝 ((basis _).coord u H))) :
    let c := packet7InitialRadius D
    let T := c/2*L
    let a (n p : ℤ × ℤ) := if p = n then ((packet7C3Parameters D).Z : ℂ)⁻¹ else 0
    let k := ((L : ℂ)^2 * (packet7C3WardInitialDensity D g w₁)⁻¹) *
      ((L : ℂ)^2 * (packet7C3WardInitialDensity D g w₂)⁻¹)
    (packet7C3WardAbsorbedMarks D g L w₁ w₂ (a (-n)) (a n) 0).2.2 = k • H →
    let J := (packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single (-n) 1) (Pi.single n 1) 0).2.2
    parityMap _ J = J ∧ ∀ z, nativeOrdinaryTranslate c L T z J = J := by
  intro c T a k hJoint J
  let coord := (basis (irDim c L)).coord
  have hBare (p : ℤ × ℤ) : a p = (Pi.single p (1 : ℂ) : (ℤ × ℤ) → ℂ) := by
    funext t
    simp [a, Pi.single_apply, packet7C3_bareField_eq_one]
  have hJ : J = k • H := by
    change (packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single (-n) 1) (Pi.single n 1) 0).2.2 = _
    rw [← hBare (-n), ← hBare n]
    exact hJoint
  refine ⟨by rw [hJ, map_smul, hParity], ?_⟩
  intro z
  let F := nativeOrdinaryTranslate c L T z
  let raw (N : ℤ) :=
    (packet7C3WardUVWeight D g L N w₁ w₂ (Pi.single (-n) 1) (Pi.single n 1)).normalizedMarks.2.2
  have hRaw (u : Finset (Fin (4*irDim c L))) :
      Tendsto (fun N => coord u (raw N)) atTop (𝓝 (coord u J)) := by
    rw [hJ, map_smul, smul_eq_mul]
    refine ((hCenters u).const_mul k).congr fun N => ?_
    have h := wardUV_normalizedJoint_eq_nativeUVJointCentered D g hPos N w₁ w₂ (-n) n
    change (packet7C3WardUVWeight D g L N w₁ w₂ (a (-n)) (a n)).normalizedMarks.2.2 =
      k • (nativeUVJointDensityMode D g L N w₁ w₂ (-n) n -
        algebraMap ℂ _ (scalarPart (nativeUVJointDensityMode D g L N w₁ w₂ (-n) n))) at h
    rw [hBare (-n), hBare n] at h
    change k * _ = coord u (raw N)
    rw [show raw N = _ from h, map_smul, smul_eq_mul]
  have hPow : Tendsto (fun N : ℤ => (2 : ℝ)^N) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun y => ?_
    obtain ⟨a, ha⟩ := eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop y)
    exact ⟨a, fun N hN => (by simpa only [zpow_natCast] using ha a le_rfl : y ≤ (2 : ℝ)^(a : ℤ)).trans
      (zpow_le_zpow_right₀ (by norm_num) hN)⟩
  have hRadius : Tendsto gmt20NativeUVRadius atTop atTop :=
    hPow.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hCutoff : ∀ᶠ N in atTop, F (raw N) = raw N := by
    filter_upwards [hRadius.eventually_ge_atTop c] with N hN
    have h := (wardUVNormalizedMarks_translate D g L T hPos N hN w₁ w₂ (-n) n z).2.2
    have hCancel : finiteWindowTransferCharacter T z (-n) * finiteWindowTransferCharacter T z n = 1 := by
      simpa only [Fin.prod_univ_two, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using
        oppositeBirthCharacters_prod_eq_one T z n
    change F (raw N) = (finiteWindowTransferCharacter T z (-n) * finiteWindowTransferCharacter T z n) • raw N at h
    rwa [hCancel, one_smul] at h
  apply (basis (irDim c L)).ext_elem
  intro u
  have hEval (Y : Alg (irDim c L)) :
      coord u (F Y) = ∑ v, coord v Y * coord u (F (basis _ v)) := by
    calc
      _ = coord u (F (∑ v, coord v Y • basis (irDim c L) v)) :=
        congrArg (fun Z => coord u (F Z)) ((basis (irDim c L)).sum_repr Y).symm
      _ = _ := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun _ _ => by simp only [map_smul, smul_eq_mul]
  have hLim : Tendsto (fun N => coord u (F (raw N))) atTop (𝓝 (coord u (F J))) := by
    rw [show (fun N => coord u (F (raw N))) =
      (fun N => ∑ v, coord v (raw N) * coord u (F (basis _ v))) from funext fun N => hEval (raw N), hEval J]
    exact tendsto_finsetSum _ fun v _ => (hRaw v).mul_const _
  exact tendsto_nhds_unique hLim ((hRaw u).congr' (hCutoff.mono fun _ h => congrArg (coord u) h.symm))

/-- The full UV joint mark is even and translation invariant on opposite
transfers. Its finite-cutoff character passes through the genuine
coordinate limits on the same complex disc. -/
theorem selectedWardJointUV_even_and_neutral
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), g ∈ ball (0 : ℂ) d →
      ∀ w₁ w₂ : ℤˣ, ∀ᶠ L : ℝ in atTop,
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T := c/2*L
        ∀ n : ℤ × ℤ,
          let J := (packet7C3WardAbsorbedMarks D g L w₁ w₂ (Pi.single (-n) 1) (Pi.single n 1) 0).2.2
          parityMap _ J = J ∧ ∀ z, nativeOrdinaryTranslate c L T z J = J := by
  obtain ⟨d, hd, hSeed⟩ := selectedWardUV_oppositeTransfer_jointCutoffLimit P
  refine ⟨d, hd, ?_⟩
  intro i g hg w₁ w₂
  filter_upwards [hSeed i g hg w₁ w₂, eventually_gt_atTop (0 : ℝ)] with L hL hPos
  intro D c T n J
  obtain ⟨H, hH⟩ := hL
  obtain ⟨_, hParity, hCenters, hJoint⟩ := hH n
  exact wardJointUV_even_and_neutral_of_centeredLimit D g L hPos w₁ w₂ n (H n)
    hParity hCenters hJoint

end TiltedIsing.Impl.Reference.Packet7R1

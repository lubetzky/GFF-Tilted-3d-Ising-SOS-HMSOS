-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalStability
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVPartition
import TiltedIsing.Impl.RG.ReferenceUVNormalizedLog

/-! # Relative scalar and mixed bounds on the actual native terminal polynomial -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance sourceTerminalBoundsRing (d : ℕ) : IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

private theorem nilpotent_eq_zero_of_exp_eq_one {d : ℕ} {v : Algebra d}
    (hn : IsNilpotent v) (he : IsNilpotent.exp v = 1) : v = 0 := by
  obtain ⟨n, hpow⟩ := hn
  suffices ∀ n : ℕ, v ^ n = 0 → v = 0 by exact this n hpow
  intro n
  induction n with
  | zero =>
    intro h
    exact (one_ne_zero (by simpa only [pow_zero] using h)).elim
  | succ n ih =>
    intro h
    cases n with
    | zero => simpa only [Nat.zero_add, pow_one] using h
    | succ n =>
      apply ih
      have hz : v ^ 2 • v ^ n = (0 : Algebra d) := by
        rw [smul_eq_mul, ← pow_add, show 2 + n = n + 2 by omega]
        exact h
      have hs := IsNilpotent.exp_smul_eq_sum hz ⟨n + 2, h⟩
      rw [he, one_smul, Finset.sum_range_succ, Finset.sum_range_one] at hs
      simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
        pow_zero, pow_one, smul_eq_mul, one_mul] at hs
      have hmul : v * v ^ n = 0 := (add_left_cancel (hs.symm.trans (add_zero _).symm))
      rw [← pow_succ'] at hmul
      exact hmul

private theorem terminalConnected_mul_exp {d : ℕ} (Z K : Algebra d)
    (hZ : GrassmannEven Z) (hK : GrassmannEven K)
    (hunit : grassmannScalarPart d Z = 1) (hnK : IsNilpotent K) :
    finiteVolumeConnectedInteraction (Z * IsNilpotent.exp K) =
      finiteVolumeConnectedInteraction Z + K := by
  let f : Algebra d →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have hExp : f (IsNilpotent.exp K) = 1 := by
    rw [IsNilpotent.map_exp hnK, isNilpotent_iff_eq_zero.mp (hnK.map f), IsNilpotent.exp_zero]
  have hUnit' : grassmannScalarPart d (Z * IsNilpotent.exp K) = 1 := by
    rw [grassmannScalarPart_eq_augmentation] at hunit ⊢
    change f (Z * IsNilpotent.exp K) = 1
    rw [map_mul, hExp, mul_one]
    exact hunit
  have hEven' : GrassmannEven (Z * IsNilpotent.exp K) := by
    obtain ⟨n, hn⟩ := hnK
    rw [IsNilpotent.exp_eq_sum hn]
    apply hZ.mul
    exact (Algebra.even d).sum_mem fun i _ => (Algebra.even d).smul_mem
      ((Algebra.even d).pow_mem hK i) _
  obtain ⟨hC, hexp⟩ := finiteVolume_exp_connectedInteraction Z hZ hunit
  obtain ⟨hD, hexp'⟩ := finiteVolume_exp_connectedInteraction _ hEven' hUnit'
  have evenConnected {Y : Algebra d} (hY : GrassmannEven Y) :
      GrassmannEven (finiteVolumeConnectedInteraction Y) := by
    unfold finiteVolumeConnectedInteraction
    exact (Algebra.even d).sum_mem fun i _ => (Algebra.even d).smul_mem
      ((Algebra.even d).pow_mem ((Algebra.even d).sub_mem hY (Algebra.even d).one_mem) i) _
  let C := finiteVolumeConnectedInteraction Z
  let D := finiteVolumeConnectedInteraction (Z * IsNilpotent.exp K)
  have heC : GrassmannEven C := evenConnected hZ
  have heD : GrassmannEven D := evenConnected hEven'
  have hsum := (heC.commute K).isNilpotent_add hC hnK
  have hcomm : Commute D (C + K) := heD.commute _
  have hdiff : IsNilpotent (D - (C + K)) := by
    rw [sub_eq_add_neg]
    exact hcomm.neg_right.isNilpotent_add hD hsum.neg
  have heq : IsNilpotent.exp D = IsNilpotent.exp (C + K) := by
    rw [IsNilpotent.exp_add_of_commute (heC.commute K) hC hnK, hexp, hexp']
  change D = C + K
  apply sub_eq_zero.mp
  apply nilpotent_eq_zero_of_exp_eq_one hdiff
  rw [sub_eq_add_neg, IsNilpotent.exp_add_of_commute hcomm.neg_right hD hsum.neg, heq,
    IsNilpotent.exp_mul_exp_neg_self hsum]

/-- The difference in the rescaled prepared inputs controls both terminal
source remainders of Proposition 5.37 [`prop:last-mode-source-formula`]. The selected bare term cancels in the
connected difference, so no inverse of either selected eigenvalue is used.
The radius and coefficient here depend only on the discarded-mode count
and rescaled covariance caps. -/
theorem physicalT3_nativeSourceTerminal_le_of_preparedDifference
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
      ∀ m ≤ b, ∀ {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
      (A : AdaptedInfraredCutoffData)
      (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
      (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV₀ UV₁ : Algebra G.modes)
      (E : Fin (m + 2) ↪ Fin G.modes),
      E ∘ Fin.natAdd m = selected →
      let g i := physicalT3TerminalCovariance G A J (u J).1 selected i i
      (∀ i, i ∉ Set.range (E ∘ Fin.castAdd 2) → g i = 0) →
      (∀ i, ‖g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)‖ ≤ B) →
      GrassmannEven UV₀ → GrassmannEven UV₁ →
      let a k := grassmannScalarPart G.modes (physicalT3RegularMoment G A u k J)
      a UV₀ ≠ 0 → a UV₁ ≠ 0 →
      let V k := physicalT3NativeTerminalPrepared G A u J k E
      ‖V UV₀‖ < η → ‖V UV₁‖ < η →
      let W k := physicalT3NativeStoppedPolynomial G A u J selected k
      let aug k := grassmannScalarPart 2 (W k)
      aug UV₀ ≠ 0 ∧ aug UV₁ ≠ 0 ∧
      ‖physicalT3NativeSourceScalarIncrement (a UV₀) (a UV₁) (aug UV₀) (aug UV₁)‖ ≤
        C * ‖V UV₁ - V UV₀‖ ∧
      ‖finiteVolumeConnectedInteraction ((aug UV₁)⁻¹ • W UV₁) -
        finiteVolumeConnectedInteraction ((aug UV₀)⁻¹ • W UV₀)‖ ≤
        C * ‖V UV₁ - V UV₀‖ := by
  obtain ⟨η, C, hη, hC, hbound⟩ := physicalT3_terminalSelectedSource_stability b B hB
  refine ⟨η, C, hη, hC, ?_⟩
  intro m hm T G A u J selected UV₀ UV₁ E hE g hsupp hg he₀ he₁ a ha₀ ha₁ V hv₀ hv₁ W aug
  let g' (i : Fin m) := g (E (Fin.castAdd 2 i)) / (T.scale : ℂ)
  let Z k := finiteVolumeShellMoment (Matrix.diagonal g')
    (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
    (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))) (NormedSpace.exp (V k))
  let α k := grassmannScalarPart 2 (Z k)
  let Q := physicalT3NativeStoppedInteraction G A u J selected
  let bare w := (T.scale : ℂ) *
    (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
  let K := bilinearForm 2 (Matrix.diagonal bare)
  have hK : IsNilpotent K := ⟨_, bilinearForm_pow_eq_zero _⟩
  obtain ⟨hz₀, hz₁, hs, hc⟩ := hbound m hm g' hg (V UV₀) (V UV₁) hv₀ hv₁
  change α UV₀ ≠ 0 at hz₀
  change α UV₁ ≠ 0 at hz₁
  have hactive (k : Algebra G.modes) (he : GrassmannEven k) (ha : a k ≠ 0) :
      Q k = a k • Z k :=
    physicalT3_nativeStoppedInteraction_eq_activeMoment G A u J selected k E hE hsupp he ha
  have hscalar (k : Algebra G.modes) (he : GrassmannEven k) (ha : a k ≠ 0) :
      aug k = a k * α k := by
    have hw : W k = Q k * IsNilpotent.exp K :=
      physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare G A u J selected k
    let f : Algebra 2 →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
    have hf : f (IsNilpotent.exp K) = 1 := by
      rw [IsNilpotent.map_exp hK, isNilpotent_iff_eq_zero.mp (hK.map f), IsNilpotent.exp_zero]
    change grassmannScalarPart 2 (W k) = _
    rw [hw, grassmannScalarPart_eq_augmentation]
    change f (Q k * IsNilpotent.exp K) = _
    rw [map_mul, hf, mul_one, hactive k he ha, map_smul, smul_eq_mul]
    exact congrArg (a k * ·) (DFunLike.congr_fun (grassmannScalarPart_eq_augmentation 2) (Z k)).symm
  have haZ₀ := hscalar UV₀ he₀ ha₀
  have haZ₁ := hscalar UV₁ he₁ ha₁
  have hconn (k : Algebra G.modes) (he : GrassmannEven k) (ha : a k ≠ 0) (hz : α k ≠ 0) :
      finiteVolumeConnectedInteraction ((aug k)⁻¹ • W k) =
        finiteVolumeConnectedInteraction ((α k)⁻¹ • Z k) + K := by
    have hw : W k = Q k * IsNilpotent.exp K :=
      physicalT3NativeStoppedPolynomial_eq_interaction_mul_bare G A u J selected k
    rw [hw, ← smul_mul_assoc, hscalar k he ha, hactive k he ha, smul_smul, mul_inv,
      mul_comm (a k)⁻¹, mul_assoc, inv_mul_cancel₀ ha, mul_one]
    apply terminalConnected_mul_exp
    · have hq := (physicalT3_nativeStoppedInteraction_even_of_uvEven G A u J selected k he).smul
          ((a k)⁻¹ * (α k)⁻¹)
      change GrassmannEven (((a k)⁻¹ * (α k)⁻¹) • Q k) at hq
      rwa [hactive k he ha, smul_smul, mul_comm (a k)⁻¹, mul_assoc, inv_mul_cancel₀ ha,
        mul_one] at hq
    · exact bilinearForm_even _
    · change grassmannScalarPart 2 ((α k)⁻¹ • Z k) = _
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hz]
    · exact hK
  refine ⟨haZ₀.symm ▸ mul_ne_zero ha₀ hz₀, haZ₁.symm ▸ mul_ne_zero ha₁ hz₁, ?_, ?_⟩
  · rw [physicalT3NativeSourceScalarIncrement, haZ₀, haZ₁, mul_div_cancel_left₀ _ ha₀,
      mul_div_cancel_left₀ _ ha₁]
    exact hs
  · rw [hconn UV₁ he₁ ha₁ hz₁, hconn UV₀ he₀ ha₀ hz₀, add_sub_add_right_eq_sub]
    exact hc

end

end TiltedIsing.Impl.RG.Packet3

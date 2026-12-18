-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarReceivingMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartCovarianceMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellSharedInput
import Mathlib.Tactic.Ring

/-! # Weighted norm of the lifted receiving chart at scalar one -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical

/-- The product of the one-site normalizations is paid on the whole
emitted word. The bound also applies in the transported slot order. -/
theorem physicalFieldBarePlanarLiftWord_unit_norm_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O)
    {n m : ℕ} (p : Fin (n+2) → HexVertex)
    (hUnit : ∏ i, ‖physicalFieldBarePlanarSiteUnit G (p i)‖ = 1)
    (e : Fin m → HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    {κ ρ s R : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let a := κ * Real.sqrt s
    let g (f : Fin 2) (k : ℝ × ℝ) :=
      let q := physicalTorusChartDifference k (O.shell.p f)
      (adaptedInfraredCutoff O 0 q : ℂ) /
        (1 + physicalT3NativeUVJetCorrection O (sourceFastSetup S.family S.member) f q)
    (∀ f, firstStepTorusWeightedNorm Γ a (torusFirstStepMovingPeriodicRow T G.twist (g f)) ≤ R) →
    let z (i : Fin (n+2)) : HexCoord ⧸ Γ := torusFirstStepModeCoordinates (p i).1
    let recv (v : Fin (n+2) → Fin 2) (x : Fin (n+2) → HexCoord ⧸ Γ) :=
      ∏ i, physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O (p i))
        (label i (v i)) (x i)
    let word := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n
      (fun j x => ((n+2).factorial : ℂ) *
        Function.extend (fun v : Fin (n+2) → Fin 2 => fun i => (label i (v i), JetMultiIndex.zero))
          (fun v => (1 : ℂ) * recv v x) (fun _ => 0) j)
    ‖word‖ ≤ Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e z))) *
      (2 * R * ρ * Real.sqrt s)^(n+2) / s^2 := by
  intro Γ a g hg z recv word
  let f i (v : Fin 2) (x : HexCoord ⧸ Γ) :=
    physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O (p i))
      (label i v) (x + z i)
  let mass (i : Fin (n+2)) (l : Fin 4) := firstStepTorusWeightedNorm Γ a (fun x =>
    physicalT3AssignedSiteReadout G (physicalFieldBarePlanarSmoothWave G S O (p i)) l (x + z i))
  have hNonneg i l : 0 ≤ mass i l := Finset.sum_nonneg fun _ _ => by positivity
  have hmass i : (∑ v, firstStepTorusWeightedNorm Γ a (f i v)) ≤
      ‖physicalFieldBarePlanarSiteUnit G (p i)‖ * (2 * R) := by
    calc
      _ = ∑ l ∈ Finset.univ.map (label i), mass i l := by rw [Finset.sum_map]
      _ ≤ ∑ l, mass i l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun l _ _ => hNonneg i l)
      _ = _ * ∑ v, firstStepTorusWeightedNorm Γ a (torusFirstStepMovingPeriodicRow T G.twist (g v)) :=
        physicalFieldBarePlanarSmoothWave_weightedMass G S O hO (p i) a
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun w _ => hg w).trans_eq (by simp [two_mul])) (norm_nonneg _)
  have hprod : (∏ i, ∑ v, firstStepTorusWeightedNorm Γ a (f i v)) ≤ (2 * R)^(n+2) := by
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun v _ => hNonneg i (label i v))
      (fun i _ => hmass i)).trans_eq ?_
    rw [Finset.prod_mul_distrib, hUnit, one_mul]
    simp
  let encode A := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n
    (fun j x => ((n+2).factorial : ℂ) *
      Function.extend (fun v : Fin (n+2) → Fin 2 => fun i => (label i (v i), JetMultiIndex.zero))
        (fun v => A * ∏ i, f i (v i) (x i - z i)) (fun _ => 0) j)
  have hshift v x : (∏ i, f i (v i) (x i - z i)) = recv v x := by
    simp only [f, recv, sub_add_cancel]
  have hOne : encode 1 = word := by simp only [encode, hshift, word]
  have hZero : encode 0 = 0 := by
    apply sourcedJetChartDecode_injective Γ e 2 κ ρ s hρ hs
    simp only [encode, sourcedJetChartOfDegree_decode, zero_mul, Function.extend_const]
    funext k j x
    have hDecode : sourcedJetChartDecode Γ e 2 κ ρ s 0 k j x = 0 := by
      simp only [sourcedJetChartDecode, lp.coeFn_zero, Pi.zero_apply, zero_div]
    rw [hDecode]
    by_cases hk : n = k
    · subst k
      simp only [sourcedJetRowsOfDegree, dite_true, mul_zero]
    · simp only [sourcedJetRowsOfDegree, dite_eq_right hk, Pi.zero_apply]
  have hnorm := physicalT3_uvSlottedScalar_sub_norm_of_sameReadout Γ e z hκ hρ hs label f 1 0
  change ‖encode 1 - encode 0‖ ≤ _ at hnorm
  rw [hOne, hZero, sub_zero, sub_zero, norm_one, mul_one] at hnorm
  refine hnorm.trans ((mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_)
  rw [show 2 * R * ρ * Real.sqrt s = (ρ * Real.sqrt s) * (2 * R) by ring, mul_pow]
  ring

end TiltedIsing.Impl.RG.Packet3

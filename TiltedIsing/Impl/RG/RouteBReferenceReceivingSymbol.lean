-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedRun
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorExteriorSource
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.CommonSignedTreeKernelSourceSampler
import Mathlib.Tactic

/-! # Singleton and pair transport into the next prescribed C.3 shell -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor

/-- The next prescribed singleton symbol differs from the normalized
untrimmed carry by exactly the prescribed local atom minus the normalized
zero-momentum readout. The equality uses the trim on its tested
plateau, including tests with nonzero source transfer. -/
theorem Item5PrimitivePrefix.routeB_singleton_symbol_of_f54 {D : KernelChart}
    (B : Item5PrimitivePrefix D) (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2)
    (q : Fin 2 → ℝ × ℝ) :
    let ζ := 1 + (B.history (k+1)).2
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
    let W := orderedField (B.paired k) (B.sourcePrepared k) [e]
    let R := bilinear e (D.sourceR (k+1) e W) α
    (∀ m, Summable (fun x => R m x * jetSymbolPhase α q x)) →
    sourceBilinearSymbol α R q =
      sourceBilinearSymbol α (bilinear e W α) q - B.bilinearRead k e i j →
    sourceBilinearSymbol α (bilinear e (B.sourcePrepared (k+1) [e]) α) q =
      ζ⁻¹ * sourceBilinearSymbol α (bilinear e W α) q +
        (B.source (k+1) e i j - ζ⁻¹ * B.bilinearRead k e i j) := by
  intro ζ α W R hSum hF54
  let l := B.source (k+1) e
  let L := bilinear e (sourceLocal e l) α
  have hK : bilinear e (B.sourcePrepared (k+1) [e]) α =
      fun m x => ζ⁻¹ * R m x + L m x := by
    funext m x
    have hk : k + 1 ≠ 0 := by omega
    simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
      Item5PrimitivePrefix.sourcePrefix, ite_true, and_true, ite_eq_left hk,
      bilinear, sourceRGRawAdd, sourceRGRawNormalize, pow_one, Nat.reduceDiv,
      R, W, ζ, L, l, Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last]
  have hLocal : sourceBilinearSymbol α L q = l i j :=
    prescribedSourceLocal_symbol e l i j q
  have hS : ∀ m, Summable (fun x => L m x * jetSymbolPhase α q x) := by
    intro m
    apply summable_of_ne_finset_zero (s := {0})
    intro x hx
    have h0 : x ≠ 0 := fun h => hx (Finset.mem_singleton.mpr h)
    have lzero : L m x = 0 := by
      rw [show L m x = (if m = (fun _ => JetMultiIndex.zero) ∧ x = 0 then l i j else 0) from
        singletonSourceLocal_ordered e l i j m x]
      simp only [h0, and_false, ite_false]
    rw [lzero, zero_mul]
  have hAdd : sourceBilinearSymbol α (fun m x => ζ⁻¹ * R m x + L m x) q =
      ζ⁻¹ * sourceBilinearSymbol α R q + sourceBilinearSymbol α L q := by
    unfold sourceBilinearSymbol
    simp only [add_mul, mul_assoc]
    simp_rw [(fun m => ((hSum m).mul_left ζ⁻¹).tsum_add (hS m)), tsum_mul_left,
      add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hK, hAdd, hF54, hLocal]
  dsimp only [l]
  ring

/-- A retained pair goes into the next sourced contraction with its full
untrimmed carry and the single prescribed field conversion. -/
theorem Item5PrimitivePrefix.routeB_pair_prepared_succ {D : KernelChart}
    (B : Item5PrimitivePrefix D) (k : ℕ) (e f : CoefficientRgEdge) :
    B.sourcePrepared (k+1) [e,f] = sourceRGRawNormalize (1 + (B.history (k+1)).2)
      (orderedField (B.paired k) (B.sourcePrepared k) [e,f]) := by
  funext n a x
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    Item5PrimitivePrefix.sourcePrefix, List.cons_ne_nil, ite_false, and_false,
    sourceRGRawAdd, add_zero, Item5PrimitivePrefix.state, KernelChart.z, Fin.val_last]

/-- The physical sampler pays the test and the remainder sum of
the prescribed singleton from finite incoming bilinear mass. -/
theorem Item5PrimitivePrefix.routeB_singleton_symbol_of_mass (A : AdaptedInfraredCutoffData) :
    ∃ κcap > (0 : ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ κcap →
    ∀ (B : Item5PrimitivePrefix (physicalKernelChart A false))
      (k : ℕ) (e : CoefficientRgEdge) (i j : Fin 2) (q : Fin 2 → ℝ × ℝ),
      let G := physicalNativeShellChart A
      let ζ := 1 + (B.history (k+1)).2
      let W := orderedField (B.paired k) (B.sourcePrepared k) [e]
      let H := bilinear e W
      let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel j]
      (∀ a m x (π : Equiv.Perm (Fin 2)), H (a ∘ π) (m ∘ π) (x ∘ π) =
        (π.sign : ℂ) * H a m x) →
      sourceBilinearMass κ (infraredScale G.shell k) H < ⊤ →
      (∀ a, momentumNorm (q a) ≤ jetEnlargedSamplingRadius G (k+1)) →
      sourceBilinearSymbol α (bilinear e (B.sourcePrepared (k+1) [e]) α) q =
        ζ⁻¹ * sourceBilinearSymbol α (H α) q +
          (B.source (k+1) e i j - ζ⁻¹ * B.bilinearRead k e i j) := by
  let C := physicalKernelChart A false
  let G := physicalNativeShellChart A
  obtain ⟨κcap, hcap, hStep⟩ := C.sourceStepCert G rfl rfl
  refine ⟨κcap, hcap, ?_⟩
  intro κ hκ hκcap
  obtain ⟨_, _, hStep⟩ := hStep κ hκ hκcap
  intro B k e i j q _ ζ W H α halt hMass hq
  let R := bilinear e (C.sourceR (k+1) e W)
  obtain ⟨hSymbol, hGain⟩ := hStep k e W halt hMass
  have hR : sourceBilinearMass κ (infraredScale G.shell (k+1)) R < ⊤ :=
    hGain.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass)
  have hSect : sectorMass κ (infraredScale G.shell (k+1)) (R α) < ⊤ := by
    rw [sourceBilinearMass_eq_sum] at hR
    exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ α)).trans_lt hR
  have hs : 0 < infraredScale G.shell (k+1) :=
    div_pos G.shell.dStar.property (by positivity)
  have hSum (m : Fin 2 → JetMultiIndex) :
      Summable (fun x => R α m x * jetSymbolPhase α q x) := by
    apply Summable.of_norm
    simpa only [norm_mul, phase_norm, mul_one] using
      sector_summable hs hκ.le (R α) hSect m
  have hα : (α 0).val % 2 ≠ (α 1).val % 2 := by
    change (jetBlackLabel i).val % 2 ≠ (jetWhiteLabel j).val % 2
    fin_cases i <;> fin_cases j <;> decide
  have hF54 := hSymbol α hα q hq
  rw [Loc.remainder, C.loc.project_source_bilinear α hα] at hF54
  exact B.routeB_singleton_symbol_of_f54 k e i j q hSum hF54

end TiltedIsing.Impl.RG.Packet3

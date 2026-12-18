-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryChangeCard
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAnchor
import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPlaquetteUnion
import TiltedIsing.Impl.Sos.MixedEnvelopesGasComponents

/-! # Anchored absolute activity bound for auxiliary interaction marks

See the proof of Proposition 3.33 [`prop:interface-perturbed-absolute-history`]; Step 2 of the proof of Proposition 4.15 [`st:interface-completion-gas`].
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal symmDiff
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
  (X : AuxiliaryInterfaceHistory (U.sectorEquiv s))

local notation "S" => U.sectorEquiv s
local notation "ref" => auxiliaryReference S
local notation "Blocks" => auxiliaryHistoryExpandedComponents X

private theorem auxiliaryContactingBlocks_nonempty_iff
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (x : U.family.Label (some s)) :
    (auxiliaryContactingBlocks U s X x).Nonempty ↔
      ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x := by
  have hall : (fun B : AuxiliaryHistoryBaseComponent X => ∃ K ∈ Blocks, B ∈ K) = fun _ => True := by
    funext B
    apply propext
    refine ⟨fun _ => trivial, fun _ => Finset.mem_biUnion.mp ?_⟩
    change B ∈ (Blocks).biUnion id
    rw [(auxiliaryHistoryExpandedComponents_isOverlapPartition X).1]
    exact Finset.mem_univ B
  have hmem (σ : TiltedIsing.Impl.Tetris.Cube → Bool) (p : U.family.Plaquette (some s))
      (hf : (auxiliaryInterfacePlaquettes S σ).Finite) :
      p ∈ interfacePerturbedContactFaces U s σ ↔
        U.auxiliaryPlaquetteEquiv s p ∈ auxiliaryInterfacePlaquettes S σ := by
    rw [← Finset.mem_coe, coe_interfacePerturbedContactFaces U s σ hf]
    constructor
    · rintro ⟨q, hq, he⟩
      rwa [← he, Equiv.apply_symm_apply]
    · intro hp
      exact ⟨_, hp, (U.auxiliaryPlaquetteEquiv s).symm_apply_apply p⟩
  have hchange (p : U.family.Plaquette (some s)) :
      p ∈ auxiliaryHistoryContactChange U s X ↔
        ∃ K ∈ Blocks, U.auxiliaryPlaquetteEquiv s p ∈
          (auxiliaryInterfacePlaquettes S (cylInterfaceRestrictedInterface X.history (· ∈ K)) ∆
            auxiliaryInterfacePlaquettes S ref) := by
    have h := auxiliarySelected_plaquetteChange_iff X hS Blocks (fun _ h => h)
      (U.auxiliaryPlaquetteEquiv s p)
    rw [hall, auxiliaryRestrictedInterface_all X] at h
    simpa only [auxiliaryHistoryContactChange, Finset.mem_symmDiff, Set.mem_symmDiff,
      hmem _ _ (auxiliaryHistory_plaquettes_finite U s X hS),
      hmem _ _ (auxiliaryReference_plaquettes_finite S)] using h
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨hK, p, hp, hpK⟩ := Finset.mem_filter.mp hK
    exact ⟨p, (hchange p).mpr ⟨K, hK, hpK⟩, hp⟩
  · rintro ⟨p, hp, hpC⟩
    obtain ⟨K, hK, hpK⟩ := (hchange p).mp hp
    exact ⟨K, Finset.mem_filter.mpr ⟨hK, p, hpC, hpK⟩⟩

private theorem auxiliaryInteractionWeight_fiber_abs_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (t : ℝ) (ht : 4 * (C₀ : ℝ) * Real.log 3 ≤ t) (x : U.family.Label (some s)) :
    (∑' J : AuxiliaryInteractionSupport X, ENNReal.ofReal |auxiliaryInteractionWeight U s X t (J, x)|) ≤
      if ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x then
        ENNReal.ofReal |U.family.coefficient (some s) x| *
          ENNReal.ofReal (Real.exp (-(3 * t * (U.family.mass (some s) x : ℝ) / 4))) else 0 := by
  let a := |contactActivity U.family t (some s) x|
  let d := fun J => Int.natAbs (interfacePerturbedMobiusCoefficient (auxiliaryBlockContact U s X x) J)
  have heq : (∑' J : AuxiliaryInteractionSupport X,
      ENNReal.ofReal |auxiliaryInteractionWeight U s X t (J, x)|) =
      ENNReal.ofReal a * ((∑ J ∈ (Blocks).powerset.erase ∅, d J : ℕ) : ℝ≥0∞) := by
    rw [tsum_fintype, Nat.cast_sum, Finset.mul_sum,
      ← Finset.sum_coe_sort ((Blocks).powerset.erase ∅)
        (fun J => ENNReal.ofReal a * (d J : ℝ≥0∞))]
    apply Finset.sum_congr rfl
    intro J _
    rw [auxiliaryInteractionWeight, abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs]
    change ENNReal.ofReal (a * (d J.1 : ℝ)) = _
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_natCast]
  rw [heq]
  have hsum := auxiliaryBlockMobius_absSum_le U s X hS x
  simp only [auxiliaryContactingBlocks_nonempty_iff U s X hS x] at hsum
  by_cases hex : ∃ p ∈ auxiliaryHistoryContactChange U s X, p ∈ U.family.carrier (some s) x
  · rw [ite_eq_left hex] at hsum ⊢
    refine (mul_le_mul' (le_refl (ENNReal.ofReal a)) (Nat.cast_le.mpr hsum)).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (abs_nonneg _),
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hm : (0 : ℝ) ≤ (U.family.mass (some s) x : ℝ) := Nat.cast_nonneg _
    have hlog : (C₀ : ℝ) * Real.log 3 ≤ t / 4 := by linarith
    have hk : ((C₀ * U.family.mass (some s) x : ℕ) : ℝ) * Real.log 3 ≤
        t * (U.family.mass (some s) x : ℝ) / 4 := by
      push_cast
      nlinarith [mul_nonneg hm (sub_nonneg.mpr hlog)]
    have h := interface_activity_mul_pow_le U.family t (some s) x
      (C₀ * U.family.mass (some s) x) hk
    push_cast
    exact h
  · rw [ite_eq_right hex] at hsum ⊢
    have hzero : (∑ J ∈ (Blocks).powerset.erase ∅, d J) = 0 := Nat.eq_zero_of_le_zero hsum
    simp [hzero]

/-- The total absolute interaction activity of one actual history is charged to the changed
contact plaquettes. Its window bound is the activity rate times (2|W|+E). -/
theorem auxiliaryInteractionWeight_abs_le
    (hS : 0 < lozengeCount (S).n (S).Θ₁ (S).Θ₂ (S).matching 2)
    (t : ℝ) (ht : U.threshold ≤ t) (ht₃ : 4 * (C₀ : ℝ) * Real.log 3 ≤ t)
    (W : Finset (CylOrientedFace (auxiliaryPeriodMap S)))
    (hW : X.history.ExpandedFootprintsIn (W : Set _)) :
    (∑' m : AuxiliaryInteractionMark U s X, ENNReal.ofReal |auxiliaryInteractionWeight U s X t m|) ≤
      ENNReal.ofReal ((2 * (W.card : ℝ) + X.history.excess) *
        (U.normC * Real.exp (-U.normc * t))) := by
  let D := auxiliaryHistoryContactChange U s X
  let f := fun m : AuxiliaryInteractionMark U s X =>
    ENNReal.ofReal |auxiliaryInteractionWeight U s X t m|
  change (∑' m, f m) ≤ _
  rw [← (Equiv.prodComm (U.family.Label (some s)) (AuxiliaryInteractionSupport X)).tsum_eq f]
  change (∑' m : U.family.Label (some s) × AuxiliaryInteractionSupport X, f (m.2, m.1)) ≤ _
  rw [ENNReal.tsum_prod']
  refine (ENNReal.tsum_le_tsum (auxiliaryInteractionWeight_fiber_abs_le U s X hS t ht₃)).trans ?_
  refine (interfaceAnchoredLabelSum_le U t ht (some s) D).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (auxiliaryHistoryContactChange_card_le U s X hS W hW)
    (mul_nonneg U.normC_pos.le (Real.exp_nonneg _))

end
end TiltedIsing.Impl.Interface

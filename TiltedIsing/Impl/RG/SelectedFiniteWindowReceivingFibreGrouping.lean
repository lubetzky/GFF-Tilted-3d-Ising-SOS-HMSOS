-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import Mathlib.Tactic

/-! # Grouping signed periodic receiving measures by jet and source colours -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- In a fixed sector, the signed setwise sums of the canonical jet fibres
have total mass at most the original row mass. This includes local atoms
with the same ordered jet and source-colour labels as Taylor branches. -/
theorem finiteWindowReceivingFibreGrouping_of_mass
    {I : Type*} [Countable I] {f m : ℕ} (hf : 0 < f)
    (T κ a s r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s)
    (p : I → (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3))
    (d : I → Fin f → List (Fin 2)) (row : I → VM f m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).1) = ordinaryJetOrder (d i))
    (hMass : nativeJetFamilyMass (fun _ : I => f) T κ a s r d row < ⊤) :
    ∃ v : ((Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) → VM f m,
      (∀ z E, MeasurableSet E →
        HasSum (fun i : {i // p i = z} => row i.val E) (v z E)) ∧
      nativeJetFamilyMass (fun _ => f) T κ a s r
        (fun z => selectedPlaneDirections ∘ z.1) v ≤
        nativeJetFamilyMass (fun _ : I => f) T κ a s r d row := by
  classical
  let F (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) := {i // p i = z}
  let W (x : Pos f m) := referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i)
  let price (z : (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)) :=
    ENNReal.ofReal (a^f * (Real.sqrt s)^f *
      s^(ordinaryJetOrder (selectedPlaneDirections ∘ z.1) + m) / s^2)
  have hPrice (z) : price z ≠ 0 := by
    change ENNReal.ofReal (a^f * (Real.sqrt s)^f *
      s^(ordinaryJetOrder (selectedPlaneDirections ∘ z.1) + m) / s^2) ≠ 0
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hEq (z) (i : F z) :
      nativeJetMass T κ a s r (d i.val) (row i.val) =
        price z * ∫⁻ x, W x ∂(row i.val).variation := by
    rw [nativeJetMass, ← hd, i.property]
  have hFin (z) : (∑' i : F z, ∫⁻ x, W x ∂(row i.val).variation) ≠ ⊤ := by
    intro htop
    have hsmall : (∑' i : F z, nativeJetMass T κ a s r (d i.val) (row i.val)) < ⊤ :=
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun i => nativeJetMass T κ a s r (d i) (row i))).trans_lt hMass
    simp_rw [hEq] at hsmall
    rw [ENNReal.tsum_mul_left, htop, ENNReal.mul_top (hPrice z)] at hsmall
    exact (lt_irrefl _ hsmall)
  let : Nonempty (Slots f m) := ⟨.inl ⟨0,hf⟩⟩
  have hW (x : Pos f m) : 1 ≤ W x := referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _
  have hWords (z) := exists_receivingWord_of_weightedHistoryMass
    (fun i : F z => row i.val) W hW _ (hFin z) le_rfl
  choose v hv hsigned using hWords
  refine ⟨v, hsigned, ?_⟩
  unfold nativeJetFamilyMass
  rw [← ENNReal.tsum_fiberwise (fun i => nativeJetMass T κ a s r (d i) (row i)) p]
  refine ENNReal.tsum_le_tsum fun z => ?_
  change price z * (∫⁻ x, W x ∂(v z).variation) ≤
    ∑' i : F z, nativeJetMass T κ a s r (d i.val) (row i.val)
  rw [tsum_congr (hEq z), ENNReal.tsum_mul_left]
  exact mul_le_mul' le_rfl (hv z)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionSectorSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope
import TiltedIsing.Impl.RG.JetKernelOneStepWeightGluing
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumNativeJointMass

/-! # The same singleton mass in the source and field pins -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The source-disc mass at an origin edge pays the one-source raw sector.
The field pin changes by a translation of the entire ordered word, with
the same diameter, jet weight, and field factorial. -/
theorem routeB_singletonCorrectionSector_summable_of_discMass
    {p : Fin 2 → ℝ × ℝ} (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U)
    (e : Fin 3) {κ ρ s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 < s)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖) :
    Summable (correctionSectorRow U (fun _ : Fin 1 => e) κ ρ s) := by
  classical
  let disc (i : HmsosSampledSourceCoefficient) :=
    hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖
  let row := correctionSectorRow U (fun _ : Fin 1 => e) κ ρ s
  let E (n : ℕ) : CorrectionPositiveWord n 1 ≃ (Fin (n+2) → JetLeg) × (Fin (n+2) → Pt) :=
    { toFun := fun u => (Prod.fst ∘ u.1.val, fun l => (u.1.val l).2 - u.2 0)
      invFun := fun u => (⟨fun l => (u.1 l, u.2 l - u.2 0), sub_self _⟩, fun _ => -u.2 0)
      left_inv := by
        intro u
        have hp : (u.1.val 0).2 = 0 := u.1.property
        apply Prod.ext
        · apply Subtype.ext
          funext i
          change ((u.1.val i).1, (u.1.val i).2 - u.2 0 - ((u.1.val 0).2 - u.2 0)) = u.1.val i
          rw [hp]
          apply Prod.ext
          · rfl
          · dsimp
            abel
        · funext i
          have hi : i = 0 := Subsingleton.elim _ _
          subst i
          change -((u.1.val 0).2 - u.2 0) = u.2 0
          simp [hp]
      right_inv := by
        intro u
        apply Prod.ext
        · rfl
        · funext i
          change u.2 i - u.2 0 - -u.2 0 = u.2 i
          abel }
  have hEq (n : ℕ) (u : CorrectionPositiveWord n 1) : row ⟨n,u⟩ = disc ⟨n+2, E n u⟩ := by
    let x : Fin (n+2) → Pt := Prod.snd ∘ u.1.val
    let a : Fin (n+2) → JetLeg := Prod.fst ∘ u.1.val
    let z := u.2 0
    let y : Fin (n+2) → Pt := fun i => x i - z
    have hShift : (fun i => y i + z) = x := funext fun i => sub_add_cancel (x i) z
    have hCov := hU.norm_translate z [(0,e)] (n+2) a y
    simp only [hShift, List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add] at hCov
    let Y : Fin ((n+2)+1) → Pt := Fin.cons (0 : Pt) y
    have hPlace : (fun i => Y i + z) = Fin.cons z x := by
      funext i
      exact Fin.cases (by simp [Y]) (fun l => by simp [Y, y]) i
    have hDiam := jetPositionDiameter_translate Y z
    rw [hPlace] at hDiam
    let X : Fin ((n+2)+1) → Pt := Fin.cons z x
    have hBoth : (fun i => rgIntegerDisplacement (X i)) =
        Fin.cons (rgIntegerDisplacement z) (rgIntegerDisplacement ∘ x) := by
      funext i
      exact Fin.cases (by simp [X]) (fun l => by simp [X]) i
    have hOne : Set.range (rgIntegerDisplacement ∘ u.2) = {rgIntegerDisplacement z} := by
      ext v
      constructor
      · rintro ⟨i,rfl⟩
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      · intro hv
        exact ⟨0, (Set.mem_singleton_iff.mp hv).symm⟩
    have hWeight : jetPositionWeight κ s (Fin.cons 0 y) =
        Real.exp (κ * Real.sqrt (s * Metric.diam
          (Set.range (rgIntegerDisplacement ∘ x) ∪ Set.range (rgIntegerDisplacement ∘ u.2)))) := by
      unfold jetPositionWeight
      rw [← hDiam, jetKernelOneStep_diameter_eq_range, hBoth, Fin.range_cons, hOne,
        Set.union_comm, Set.singleton_union]
    change
      (ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ) / 2 - 2)) *
        (s ^ jetWordOrder a * _ / ((n+2).factorial : ℝ) *
          ‖U [(selectedPatchFourierCoord z,e)] (n+2) a x‖) =
      ((ρ * Real.sqrt s) ^ (n+2) / ((n+2).factorial : ℝ)) * s ^ jetWordOrder a *
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons 0 y)) * ‖U [(0,e)] (n+2) a y‖
    rw [hCov, ← hWeight, ← vacuumPlanar_sectorEngineering_eq n hs ρ, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hD := (summable_sigma_of_nonneg (f := disc) fun u => by
    unfold disc hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity).mp hDisc
  apply (summable_sigma_of_nonneg (f := row) fun u => by
    unfold row correctionSectorRow correctionRelativeSourceMass correctionRetainedWordWeight
    positivity).2
  refine ⟨fun n => ((E n).summable_iff.mpr (hD.1 (n+2))).congr fun u => (hEq n u).symm, ?_⟩
  refine (hD.2.comp_injective (i := fun n : ℕ => n+2) (fun _ _ h => Nat.add_right_cancel h)).congr ?_
  intro n
  exact ((tsum_congr (hEq n)).trans ((E n).tsum_eq (fun u => disc ⟨n+2,u⟩))).symm

end TiltedIsing.Impl.RG.Packet3

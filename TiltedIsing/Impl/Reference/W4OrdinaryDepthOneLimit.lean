-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysical
import TiltedIsing.Impl.Reference.W4OrdinaryMassRelabel
import TiltedIsing.Impl.Reference.W4SectorZeroRows

/-! # The ordinary depth-one comparison on the combined W4 labels -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem shellMass_congr
    {I : Fin 2 → Type*} {A B : NativePositionWordLabels I} (h : A = B)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L κ ρ r : ℝ)
    (a : ∀ m, NativePositionLocalLabel m → ℂ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * (packet7InitialRadius D / 2 * L))]
    {U V : NativePositionWords A} {U' V' : NativePositionWords B}
    (hu : HEq U U') (hv : HEq V V') :
    let T := packet7InitialRadius D / 2 * L
    let X := nativePositionShellWordLabels A nativePositionLocalWordLabels
    let Y := nativePositionShellWordLabels B nativePositionLocalWordLabels
    nativeJetFamilyMassAt (X.degree 0) T κ ρ r r (X.directions 0)
      (nativePositionShellRowsT_withContacts A D g 0 L U 0 -
        nativePositionShellRowsP A nativePositionLocalWordLabels D g 0 V a 0) =
    nativeJetFamilyMassAt (Y.degree 0) T κ ρ r r (Y.directions 0)
      (nativePositionShellRowsT_withContacts B D g 0 L U' 0 -
        nativePositionShellRowsP B nativePositionLocalWordLabels D g 0 V' a 0) := by
  subst B
  rw [eq_of_heq hu, eq_of_heq hv]

private theorem torusTrack_one_zero
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ)
    (u : ℝ → NativePositionWords base.2) (L : ℝ)
    (hT : 0 < packet7InitialRadius D / 2 * L) :
    letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
    letI : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * (packet7InitialRadius D / 2 * L)) :=
      ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
    nativePositionTorusTrack base D g 0 u 1 L 0 =
      nativePositionShellRowsT_withContacts base.2 D g 0 L (u L) 0 := by
  letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
  letI : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * (packet7InitialRadius D / 2 * L)) :=
    ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) hT⟩
  have hShell : nativePositionTorusTrackShell base D g 0 0 L (u L) =
      nativePositionShellRowsT_withContacts base.2 D g 0 L (u L) := by
    unfold nativePositionTorusTrackShell
    exact dite_eq_left hT
  exact congrArg (fun Y => Y 0) hShell

/-- The ordinary depth-one comparison transfers to the combined W4 shell
with the same ordinary incoming seeds and prescribed ordinary contacts. -/
theorem nativeW4_ordinaryDepthOne_tendsto_of_ordinaryTrack
    (D : AdaptedInfraredCutoffData) (g : ℂ) (κ ρ : ℝ)
    (u : ℝ → NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (v : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2)
    (h : let base := nativePositionOrdinaryTrackSeedLabels
      let labels := (nativePositionTrackLabels base 1).2
      Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0)
        (packet7InitialRadius D / 2 * L) κ ρ (1/2) (1/2) (labels.directions 0)
        (nativePositionTorusTrack base D g 0 u 1 L 0 -
          nativePositionPlaneTrack base D g 1 0 v 1 0)) atTop (𝓝 0)) :
    let base := Packet7W1SelectedCombinedBase D 1
    let labels := (nativePositionTrackLabels base 1).2
    let a : ∀ m, NativePositionLocalLabel m → ℂ := Fin.cases
      (nativePositionPrescribedContacts D g 1 1 0)
      (fun _ β => (packet7C3ComplexOutgoingDensity D g 0 1)⁻¹ *
        nativePositionPrescribedMarkedContacts D g 1 1 β)
    let outgoingP : NativePositionWords labels :=
      nativePositionShellRowsP base.2 nativePositionLocalWordLabels D g 0
        (packet7W1SelectedCombinedPlaneSeed D g 1 v) a
    Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 0)
      (packet7InitialRadius D / 2 * L) κ ρ (1/2) (1/2) (labels.directions 0)
      (nativePositionTorusTrack base D g 0 (packet7W1SelectedCombinedTorusSeed D g 1 u) 1 L 0 -
        outgoingP 0)) atTop (𝓝 0) := by
  intro base labels a outgoingP
  let A := base.2
  let e := packet7W4OrdinaryToCombined D
  have he : Function.Bijective (e 0) :=
    ⟨packet7W4OrdinaryToCombined_injective D 0, packet7W4OrdinaryToCombined_surjective_zero D⟩
  have hShell : Function.Bijective (nativePositionShellLabelMap A e
      (C := NativePositionLocalLabel) (m := 0)) :=
    ⟨packet7W4ShellLabelMap_injective A e (packet7W4OrdinaryToCombined_injective D) 0,
      packet7W4ShellLabelMap_surjective_zero A e he.surjective⟩
  have hLabels : nativePositionOrdinaryTrackSeedLabels.2 = A.pullback e :=
    packet7W4_ordinaryLabels_eq_restrict D
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hT : 0 < packet7InitialRadius D / 2 * L :=
    mul_pos (half_pos (packet7InitialRadius_pos D)) hL
  haveI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨hT⟩
  haveI : Fact (0 < ((2 : ℝ)^(0 : ℕ))⁻¹ * (packet7InitialRadius D / 2 * L)) :=
    ⟨by simpa using hT⟩
  let U := packet7W1SelectedCombinedTorusSeed D g 1 u L
  let V := packet7W1SelectedCombinedPlaneSeed D g 1 v
  have hU : HEq (fun m x => U m (e m x) : NativePositionWords (A.pullback e)) (u L) := by
    refine packet7W4Words_heq hLabels.symm _ _ fun m x => ?_
    fin_cases m
    · rfl
    · exact PEmpty.elim (show PEmpty from x)
  have hV : HEq (fun m x => V m (e m x) : NativePositionWords (A.pullback e)) v := by
    refine packet7W4Words_heq hLabels.symm _ _ fun m x => ?_
    fin_cases m
    · rfl
    · exact PEmpty.elim (show PEmpty from x)
  have hMass := nativePositionOrdinaryShell_differenceMass_pullback A e he hShell
    D g 0 L κ ρ U V a
  have hContacts : nativePositionShellRowsP nativePositionOrdinaryTrackSeedLabels.2
      nativePositionLocalWordLabels D g 0 v a 0 =
      nativePositionPlaneTrack nativePositionOrdinaryTrackSeedLabels D g 1 0 v 1 0 := by
    funext l
    cases l <;> rfl
  have hBridge := shellMass_congr hLabels.symm D g L κ ρ (1/2) a hU hV
  simp only [pow_zero, inv_one] at hMass
  have hEq := (hMass.trans hBridge).symm
  rw [torusTrack_one_zero _ D g u L hT,
    torusTrack_one_zero base D g (packet7W1SelectedCombinedTorusSeed D g 1 u) L hT,
    ← hContacts]
  exact hEq

end TiltedIsing.Impl.Reference.Packet7R1

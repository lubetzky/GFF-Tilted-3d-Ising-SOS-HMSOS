-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletLiftedOutputWeight
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPortReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletForestRate
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates
import Mathlib.Tactic

/-! # The weighted output chart of a regular moving forest -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped BigOperators Classical

private theorem lastMode_regularPortSupport
    {T : RGTorusShape} {m : ℕ} {n t : Fin (m + 1) → ℕ}
    (p : Fin (m + 1) → RGPlanarPattern) (patch : ∀ i, SelectedPatchSupport (n i) (t i))
    (hb : ∀ i j, blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i))
    (hw : ∀ i j, whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i))
    (Z : Fin (m + 1) → rgPeriodLattice T.basis) :
    let R := torusFirstStepModeCoordinates
    let P (i : Fin (m + 1)) := {z : ℂ | ∃ v ∈ rgPlanarPatternSupportFinset (p i),
      z = jetShellSite (R (-v.1) - R (Z i).val)}
    (∀ i j, jetShellSite (firstBalanceBlackCentre (patch i) j - R (Z i).val) ∈ P i) ∧
      (∀ i j, jetShellSite (R (-(patch i).white j) - R (Z i).val) ∈ P i) ∧
      (∀ i s t, s ∈ P i → t ∈ P i → Real.sqrt ‖s - t‖ ≤ (rgPlanarPatternSize (p i) : ℝ)) := by
  intro R P
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases hpatch : (patch i).patch j = none
    · exact ⟨blackVertex ((patch i).black j), hb i j, by
        simp only [firstBalanceBlackCentre, hpatch, ite_true, blackVertex, selectedPatchFourierCoord,
          R, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk]⟩
    · exact ⟨whiteVertex ((patch i).white j), hw i j, by
        simp only [firstBalanceBlackCentre, hpatch, ite_false, whiteVertex, selectedPatchFourierCoord,
          R, torusFirstStepModeCoordinates, AddEquiv.coe_mk, Equiv.coe_fn_mk]⟩
  · exact fun i j => ⟨whiteVertex ((patch i).white j), hw i j, rfl⟩
  · intro i s t hs ht
    obtain ⟨v, hv, rfl⟩ := hs
    obtain ⟨w, hw', rfl⟩ := ht
    exact lastMode_liftedPatternPort_sqrtDist_le_size (p i) hv hw' _

private theorem lastMode_spatialWeight_site_sub (c : ℝ) (u v : HexCoord) :
    Real.exp (2 * c * Real.sqrt ‖jetShellSite u - jetShellSite v‖) =
      firstIntegrationSpatialWeight (2 * c) (u - v) := by
  have hsite : jetShellSite (u - v) = jetShellSite u - jetShellSite v := by
    apply Complex.ext <;> simp [jetShellSite]
  rw [← hsite]
  simp [firstIntegrationSpatialWeight, jetShellSite, Complex.norm_def,
    Complex.normSq_apply, momentumNorm, pow_two]

/-- For the actual balanced patch centres and lifted tree lines, the
diameter of the output monomial uses a separate spatial reserve. Both
tree lengths and exterior distances are measured on the same lifts as
the principal image (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularForest_outputDiameterWeight_le
    {T : RGTorusShape} {m e : ℕ} {n t : Fin (m + 1) → ℕ}
    (p : Fin (m + 1) → RGPlanarPattern)
    (patch : ∀ i, SelectedPatchSupport (n i) (t i))
    (hb : ∀ i j, blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i))
    (hw : ∀ i j, whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i))
    (Z : Fin (m + 1) → rgPeriodLattice T.basis)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ i, Fin (n i))
    (hends : ∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (root : Fin (m + 1)) (j₀ : Fin (n root))
    (l : Fin e → FirstTreePatchLabel n) (x : Fin e → HexCoord)
    (c : ℝ) (hc : 0 ≤ c) :
    let R := torusFirstStepModeCoordinates
    let Q := torusFirstStepModeQuotientEquiv T
    let black (i : Σ v, Fin (n v)) :=
      firstBalanceBlackCentre (patch i.1) i.2 - R (Z i.1).val
    let white (i : Σ v, Fin (n v)) :=
      R (-(patch i.1).white i.2) - R (Z i.1).val
    let port (i : Fin e) := if (l i).2 then white (l i).1 else black (l i).1
    Real.exp (c * Real.sqrt (finiteVolumeJetDiameter (torusFirstStepModePeriodLattice T)
      (fun i => -Q (x i : HexCoord ⧸ rgPeriodLattice T.basis)))) ≤
      ((∏ v, Real.exp (2 * c * (rgPlanarPatternSize (p v) : ℝ))) *
        ∏ i, firstIntegrationSpatialWeight (2 * c) (black (col i) - white (row i))) *
      ∏ i, Real.exp (2 * c * Real.sqrt (1 + ‖jetShellSite (port i) - jetShellSite (R (-x i))‖)) := by
  intro R Q black white port
  let Γ := torusFirstStepModePeriodLattice T
  let P (i : Fin (m + 1)) := {z : ℂ | ∃ v ∈ rgPlanarPatternSupportFinset (p i),
    z = jetShellSite (R (-v.1) - R (Z i).val)}
  obtain ⟨hblack, hwhite, hhop⟩ := lastMode_regularPortSupport p patch hb hw Z
  obtain ⟨child, parent, hchild, hparent, htree⟩ := lastMode_movingForest_rootedPorts S hS
    (fun i => (row i).1) (fun i => (col i).1) hends root
    (fun i => jetShellSite (black (col i))) (fun i => jetShellSite (white (row i))) P
    (fun i => hblack (col i).1 (col i).2) (fun i => hwhite (row i).1 (row i).2)
  have hport i : jetShellSite (port i) ∈ P (l i).1.1 := by
    dsimp only [port]
    split
    · exact hwhite (l i).1.1 (l i).1.2
    · exact hblack (l i).1.1 (l i).1.2
  have hbound := lastMode_liftedExternal_outputDiameterWeight_le Γ _
    (wickSpanningTrees_isTree hS).connected root P (jetShellSite (white ⟨root, j₀⟩))
    (hwhite root j₀) child parent hchild hparent (fun v => (rgPlanarPatternSize (p v) : ℝ))
    (fun _ => Nat.cast_nonneg _) hhop (fun i => (l i).1.1) port (fun i => R (-x i)) hport
    c 1 hc zero_le_one
  have hQ : (fun i => (R (-x i) : HexCoord ⧸ Γ)) =
      fun i => -Q (x i : HexCoord ⧸ rgPeriodLattice T.basis) := by
    funext i
    rw [← map_neg]
    exact (torusFirstStepModeQuotientEquiv_mk T (-x i)).symm
  simpa only [one_mul, Real.sqrt_one, mul_one, hQ, htree c, lastMode_spatialWeight_site_sub] using hbound

/-- If distinct exterior lifts represent the same torus site, their
actual external distances and the same forest's tree and pattern reserves
pay a nonzero period (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingRegularForest_outputCollisionWeight_le
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) {m e : ℕ} {n t : Fin (m + 1) → ℕ}
    (p : Fin (m + 1) → RGPlanarPattern)
    (patch : ∀ i, SelectedPatchSupport (n i) (t i))
    (hb : ∀ i j, blackVertex ((patch i).black j) ∈ rgPlanarPatternSupportFinset (p i))
    (hw : ∀ i j, whiteVertex ((patch i).white j) ∈ rgPlanarPatternSupportFinset (p i))
    (Z : Fin (m + 1) → rgPeriodLattice T.basis)
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ i, Fin (n i))
    (hends : ∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (root : Fin (m + 1)) (j₀ : Fin (n root))
    (l : Fin e → FirstTreePatchLabel n) (x : Fin e → HexCoord)
    (i j : Fin e) (hne : x i ≠ x j)
    (hcoll : (x i : HexCoord ⧸ rgPeriodLattice T.basis) = (x j : HexCoord ⧸ rgPeriodLattice T.basis))
    (c : ℝ) (hc : 0 ≤ c) :
    let R := torusFirstStepModeCoordinates
    let black (i : Σ v, Fin (n v)) :=
      firstBalanceBlackCentre (patch i.1) i.2 - R (Z i.1).val
    let white (i : Σ v, Fin (n v)) :=
      R (-(patch i.1).white i.2) - R (Z i.1).val
    let port (i : Fin e) := if (l i).2 then white (l i).1 else black (l i).1
    Real.exp (c * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) ≤
      ((∏ v, Real.exp (2 * c * (rgPlanarPatternSize (p v) : ℝ))) *
        ∏ i, firstIntegrationSpatialWeight (2 * c) (black (col i) - white (row i))) *
      (Real.exp (c * Real.sqrt (1 + ‖jetShellSite (port i) - jetShellSite (R (-x i))‖)) *
        Real.exp (c * Real.sqrt (1 + ‖jetShellSite (port j) - jetShellSite (R (-x j))‖))) := by
  intro R black white port
  let P (i : Fin (m + 1)) := {z : ℂ | ∃ v ∈ rgPlanarPatternSupportFinset (p i),
    z = jetShellSite (R (-v.1) - R (Z i).val)}
  obtain ⟨hblack, hwhite, hhop⟩ := lastMode_regularPortSupport p patch hb hw Z
  obtain ⟨child, parent, hchild, hparent, htree⟩ := lastMode_movingForest_rootedPorts S hS
    (fun i => (row i).1) (fun i => (col i).1) hends root
    (fun i => jetShellSite (black (col i))) (fun i => jetShellSite (white (row i))) P
    (fun i => hblack (col i).1 (col i).2) (fun i => hwhite (row i).1 (row i).2)
  have hport i : jetShellSite (port i) ∈ P (l i).1.1 := by
    dsimp only [port]
    split
    · exact hwhite (l i).1.1 (l i).1.2
    · exact hblack (l i).1.1 (l i).1.2
  let Γ := rgPeriodLattice T.basis
  have hper : x i - x j ∈ Γ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' Γ (x i - x j) = 0
    rw [map_sub]
    change (x i : HexCoord ⧸ Γ) - (x j : HexCoord ⧸ Γ) = 0
    rw [hcoll, sub_self]
  let γ := torusFirstStep_periodModeEquiv T ⟨x i - x j, hper⟩
  have hγ : γ ≠ 0 := by
    intro h
    have hp := (torusFirstStep_periodModeEquiv T).injective (h.trans (map_zero _).symm)
    exact (sub_ne_zero.mpr hne) (congrArg Subtype.val hp)
  have hbound := lastMode_liftedPort_modePeriodRate_le A hT _
    (wickSpanningTrees_isTree hS).connected root P (jetShellSite (white ⟨root, j₀⟩))
    (hwhite root j₀) child parent hchild hparent (fun v => (rgPlanarPatternSize (p v) : ℝ))
    (fun _ => Nat.cast_nonneg _) hhop (l i).1.1 (l j).1.1 (jetShellSite (port i)) (jetShellSite (port j))
    (hport i) (hport j) γ hγ c hc
  have hsite_sub (u v : HexCoord) : jetShellSite (u - v) = jetShellSite u - jetShellSite v := by
    apply Complex.ext <;> simp [jetShellSite]
  have hsite_neg (u : HexCoord) : jetShellSite (-u) = -jetShellSite u := by
    apply Complex.ext <;> simp [jetShellSite]
  have hγrel : jetShellSite γ.val = jetShellSite (R (-x j)) - jetShellSite (R (-x i)) := by
    change jetShellSite (R (x i - x j)) = _
    rw [map_sub, hsite_sub]
    simp only [map_neg, hsite_neg]
    abel
  rw [hγrel, show jetShellSite (port i) - jetShellSite (port j) +
        (jetShellSite (R (-x j)) - jetShellSite (R (-x i))) =
      (jetShellSite (port i) - jetShellSite (R (-x i))) -
        (jetShellSite (port j) - jetShellSite (R (-x j))) by abel, htree c] at hbound
  let u := jetShellSite (port i) - jetShellSite (R (-x i))
  let v := jetShellSite (port j) - jetShellSite (R (-x j))
  have hsqrt : Real.sqrt ‖u - v‖ ≤ Real.sqrt (1 + ‖u‖) + Real.sqrt (1 + ‖v‖) := by
    have htri := norm_sub_le u v
    have hu : 0 ≤ 1 + ‖u‖ := by positivity
    have hv : 0 ≤ 1 + ‖v‖ := by positivity
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv,
      mul_nonneg (Real.sqrt_nonneg (1 + ‖u‖)) (Real.sqrt_nonneg (1 + ‖v‖))]
  have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsqrt hc)
  rw [mul_add, Real.exp_add] at hexp
  simp only [lastMode_spatialWeight_site_sub] at hbound
  refine hbound.trans ?_
  let Pcost := ∏ v, Real.exp (2 * c * (rgPlanarPatternSize (p v) : ℝ))
  let Tcost := ∏ k, firstIntegrationSpatialWeight (2 * c) (black (col k) - white (row k))
  have hPcost : 0 ≤ Pcost := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hTcost : 0 ≤ Tcost := Finset.prod_nonneg fun k _ => by rw [← lastMode_spatialWeight_site_sub]; exact Real.exp_nonneg _
  change Real.exp (c * Real.sqrt ‖u - v‖) * Pcost * Tcost ≤
    Pcost * Tcost * (Real.exp (c * Real.sqrt (1 + ‖u‖)) * Real.exp (c * Real.sqrt (1 + ‖v‖)))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hPcost) hTcost).trans_eq (by ring)

end TiltedIsing.Impl.Transfer

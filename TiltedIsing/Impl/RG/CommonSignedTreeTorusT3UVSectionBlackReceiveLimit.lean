-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFiniteResolvent
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionReceiveInverse
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionAbsorption
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import Mathlib.Tactic

/-! # The black zero-jet receiving entries converge to the plane resolvent kernel

On the exhaustion of the plane by finite sections, the black zero-jet rows of the receiving resolvent
`(1 + G Jᵀ)⁻¹` of the unabsorbed covariance have entries on the black zero-jet columns equal to
the reduced flavour resolvents (`uvSection_blackReceive_entries`), which converge to the Neumann
resolvent kernel of the reduced kernel `f = ℱ⁻¹[C · jet]` of the member reserves
(`uvKernel_finiteSection_inverse_tendsto`). Cross-flavour entries vanish. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter MeasureTheory Lozenge Transfer
open scoped Topology Matrix Classical

/-- The black zero-jet receiving entries of the finite sections converge to the plane resolvent
kernel of the reduced kernel, with cross-flavour entries zero. -/
theorem uvSection_blackReceive_tendsto
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves P O M) (j : Fin 2)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (f g : Fin 2) (x y : Pt) :
    let red (a : Fin 2) (z : Pt) := shellInverseFourierInterpolation
      (fun q => vacuumPlanarSectionDiagonal O j a q * vacuumPlanarSectionJet P a q)
      (rgIntegerDisplacement z)
    Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then
        if hy : y ∈ V then
          (1 + vacuumPlanarSpatial_sectionCutoffMatrix O j V (ix V) *
            (vacuumPlanarSpatial_windowCompensator P V (ix V)).transpose)⁻¹
            ((ix V).symm ((jetBlackLabel f, JetMultiIndex.zero), ⟨x, hx⟩))
            ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), ⟨y, hy⟩))
        else 0
      else 0)
      atTop (𝓝 (if f = g then uvKernelRes (fun z => -red f z) (x - y) else 0)) := by
  intro red
  have hrows (a : Fin 2) : Summable (fun z => ‖red a z‖) ∧ ∑' z, ‖red a z‖ ≤ 1/2 := by
    obtain ⟨_, _, ha, hrow, -⟩ := hM j a
    exact ⟨ha, hrow⟩
  have hInt (a : Fin 2) (o : Option (Fin 2)) :=
    vacuumPlanarSpatial_sectionDiagonal_white_integrable P O hM j a o
  -- the entries on one finite section
  have hentry (V : Finset Pt) (hx : x ∈ V) (hy : y ∈ V) :
      (1 + vacuumPlanarSpatial_sectionCutoffMatrix O j V (ix V) *
        (vacuumPlanarSpatial_windowCompensator P V (ix V)).transpose)⁻¹
        ((ix V).symm ((jetBlackLabel f, JetMultiIndex.zero), ⟨x, hx⟩))
        ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), ⟨y, hy⟩)) =
        if f = g then (1 + Matrix.of (fun a b : V => red f (a.val - b.val)))⁻¹ ⟨x, hx⟩ ⟨y, hy⟩
        else 0 := by
    let G := vacuumPlanarSpatial_sectionCutoffMatrix O j V (ix V)
    have hCol (x y : V) (u v : Fin 2) (a : JetMultiIndex) (h : u ≠ v) :
        G ((ix V).symm ((jetBlackLabel u,JetMultiIndex.zero),x))
          ((ix V).symm ((jetWhiteLabel v,a),y)) = 0 := by
      have hb (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by
        fin_cases u <;> decide
      have hw (v : Fin 2) : infraredLabelFlavor (jetWhiteLabel v) = v := by
        fin_cases v <;> decide
      simp only [G, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply,
        sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, hb,
        hw, h, and_false, ite_false]
    have hDeq (u : Fin 2) : (1 + Matrix.of (fun x y : V =>
        ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
          G ((ix V).symm ((jetBlackLabel u,JetMultiIndex.zero),x))
            ((ix V).symm ((jetWhiteLabel u,a.elim JetMultiIndex.zero JetMultiIndex.unit),y))) :
        Matrix V V ℂ) = 1 + Matrix.of (fun x y : V => red u (x.val - y.val)) := by
      apply congrArg ((1 : Matrix V V ℂ) + ·)
      ext x y
      simp only [Matrix.of_apply, G, vacuumPlanarSpatial_sectionCutoffMatrix,
        Equiv.apply_symm_apply]
      simp_rw [show ∀ a : JetMultiIndex,
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j)).value ((jetBlackLabel u,JetMultiIndex.zero),x.val)
          ((jetWhiteLabel u,a),y.val) =
        (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j)).value ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val)
          ((jetWhiteLabel u,a),0) from fun a => by
            simpa only [sub_add_cancel, zero_add] using
              (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O j)).translate y.val
                ((jetBlackLabel u,JetMultiIndex.zero),x.val-y.val) ((jetWhiteLabel u,a),0)]
      exact vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O j) P u (x.val-y.val) (hInt u)
    have hdet (u : Fin 2) : (1 + Matrix.of (fun x y : V =>
        ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient P u a *
          G ((ix V).symm ((jetBlackLabel u,JetMultiIndex.zero),x))
            ((ix V).symm ((jetWhiteLabel u,a.elim JetMultiIndex.zero JetMultiIndex.unit),y))) :
        Matrix V V ℂ).det ≠ 0 := by
      rw [hDeq]
      exact ((hM j u).2.2.2.2.2.2 V).1
    obtain ⟨h1, -⟩ := uvSection_blackReceive_entries P V (ix V) G
      (fun x y f g a h => hCol x y f g a h) hdet
    rw [h1 (⟨x, hx⟩, f) (⟨y, hy⟩, g)]
    by_cases hfg : f = g
    · subst hfg
      simp only [ite_true]
      rw [hDeq]
    · simp [hfg]
  by_cases hfg : f = g
  · subst hfg
    simp only [ite_true]
    refine (uvKernel_finiteSection_inverse_tendsto (hrows f).1 (hrows f).2
      (by norm_num) x y).congr fun V => ?_
    by_cases hx : x ∈ V
    · by_cases hy : y ∈ V
      · simp only [hx, hy, dite_true]
        rw [hentry V hx hy]
        simp
      · simp [hx, hy]
    · simp [hx]
  · simp only [hfg, ite_false]
    refine tendsto_const_nhds.congr fun V => ?_
    by_cases hx : x ∈ V
    · by_cases hy : y ∈ V
      · simp only [hx, hy, dite_true]
        rw [hentry V hx hy]
        simp [hfg]
      · simp [hx, hy]
    · simp [hx]

end TiltedIsing.Impl.RG.Packet3


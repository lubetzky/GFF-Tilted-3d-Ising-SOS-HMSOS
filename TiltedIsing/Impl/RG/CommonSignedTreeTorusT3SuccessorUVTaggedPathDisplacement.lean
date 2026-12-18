-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedIntegratedPaths
import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import Mathlib.Tactic

/-! # Displacements of the ordered paths of the tagged native covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer Weak51

/-- The initial integrated line followed by the ordered compensator links. -/
abbrev UVTaggedIntegratedPath := Pt × (Σ n : ℕ, Fin n → Pt)

/-- Every link translates the endpoint of the preceding one. -/
@[expose] def uvTaggedPathDisplacement (a : UVTaggedIntegratedPath) : Pt :=
  a.1 + ∑ j, a.2.2 j

/-- The signed path before inserting the plane wave of the sampled mode. -/
@[expose] noncomputable def uvTaggedIntegratedPathWeight
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin 2) (z : ℂ) (a : UVTaggedIntegratedPath) : ℂ :=
  let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  g.value ((jetBlackLabel w, JetMultiIndex.zero),a.1) ((jetWhiteLabel w, JetMultiIndex.zero),0) *
    (z^a.2.1 * ∏ j, -(∑ b : Option (Fin 2), lastMode_compensatingJetCoefficient P w b *
      g.value ((jetBlackLabel w, JetMultiIndex.zero),a.2.2 j)
        ((jetWhiteLabel w, b.elim JetMultiIndex.zero JetMultiIndex.unit),0)))

/-- All sampled waves of an ordered path combine at its total displacement.
The same weighted absolute mass controls its unphased coefficient. -/
theorem uvTaggedIntegratedPath_hasSum_of_control
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (C : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ s Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = 2*s)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤ (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4*Ci*(sourceFastSetup S.family S.member).s0.val ≤ 1/2)
    (j : Fin G.modes) (z : ℂ) (hz : ‖z‖ ≤ 3/2) :
    let Γ := torusFirstStepModePeriodLattice T
    let w := (G.grid j).1
    let τ := G.flavorTwist O w
    let χ := (G.grid j).2
    let f := uvTaggedIntegratedPathWeight (sourceFastSetup S.family S.member) O w z
    let W := jetKernelOneStepLineWeight κ s
    let mass (a : UVTaggedIntegratedPath) := ‖f a‖ * (W a.1 * ∏ i, W (a.2.2 i))
    Summable mass ∧ (∑' a, mass a) ≤ 4 * (Ci/s) ∧
      HasSum (fun a : UVTaggedIntegratedPath =>
        f a * (τ (uvTaggedPathDisplacement a) * χ (-(uvTaggedPathDisplacement a : Pt ⧸ Γ))))
        (physicalTorusUVIntegratedDiagonal G O 0 j / uvTaggedImageDenominator G S O z j) := by
  intro Γ w τ χ f W mass
  let q := finiteVolumeBBFGridMomentum Γ (G.flavorTwist O) (G.grid j)
  let α := infraredShiftedCharacter Γ τ χ
  have hτ : ∀ x, ‖τ x‖ = 1 := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
    (physicalTorusBoundary G) (fun x => by simp [physicalTorusBoundary,
      torusFirstStepOrientationCharacter_norm]) w
  have hwave (x : Pt) :
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)) = α x := by
    have h := infraredShiftedCharacter_planeWave Γ τ hτ χ x
    change Complex.exp (Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ)) = _ at h
    rw [neg_mul, Complex.exp_neg, h]
    simp [α, infraredShiftedCharacter, AddChar.map_neg_eq_inv, div_eq_mul_inv, mul_comm]
  have hphase (x : Pt) : α x = τ x * χ (-(x : Pt ⧸ Γ)) := by
    simp [α, infraredShiftedCharacter, AddChar.map_neg_eq_inv, div_eq_mul_inv]
  let line (x : Pt) := (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
    ((jetBlackLabel w, JetMultiIndex.zero),x) ((jetWhiteLabel w, JetMultiIndex.zero),0) *
      Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement x) : ℂ))
  let row (a : UVTaggedIntegratedPath) := line a.1 *
    (z^a.2.1 * ∏ i, uvTaggedPlaneLink G S O j (a.2.2 i))
  have hrow (a : UVTaggedIntegratedPath) : row a = f a * α (uvTaggedPathDisplacement a) := by
    simp only [row, line, uvTaggedPlaneLink, f, uvTaggedIntegratedPathWeight,
      uvTaggedPathDisplacement, vacuumPlanarSpatial_sectionDiagonal_zero, ← neg_mul]
    change (_ * Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement a.1) : ℂ))) *
      (z^a.2.1 * ∏ i, -_ *
        Complex.exp (-Complex.I * (momentumPairing q (rgIntegerDisplacement (a.2.2 i)) : ℂ))) = _
    have hprod (u : Finset (Fin a.2.1)) : α (∑ i ∈ u, a.2.2 i) = ∏ i ∈ u, α (a.2.2 i) := by
      induction u using Finset.induction_on with
      | empty => simp
      | insert i u hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
    simp only [hwave, AddChar.map_add_eq_mul, hprod, Finset.prod_mul_distrib]
    ac_rfl
  have hn (a : UVTaggedIntegratedPath) : ‖row a‖ = ‖f a‖ := by
    rw [hrow, hphase, norm_mul, norm_mul, hτ, χ.norm_apply, mul_one, mul_one]
  obtain ⟨hs, hb, hf⟩ := uvTaggedIntegratedDiagonal_hasSum_weightedPaths_of_control G S O hO hM
    C hscale hpar hsmall j z hz
  change Summable (fun a => ‖row a‖ * (W a.1 * ∏ i, W (a.2.2 i))) at hs
  change (∑' a, ‖row a‖ * (W a.1 * ∏ i, W (a.2.2 i))) ≤ _ at hb
  simp only [hn] at hs hb
  exact ⟨hs, hb, hf.congr_fun fun a => ((hrow a).trans (by rw [hphase])).symm⟩

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

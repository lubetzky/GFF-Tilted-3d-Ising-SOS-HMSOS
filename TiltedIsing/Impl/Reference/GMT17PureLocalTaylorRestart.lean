-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalAverage
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorQuartic
public import TiltedIsing.Impl.Reference.GMT17PureLocalDerivativeExponent
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetCarry
import Mathlib.Tactic

/-! # Restart with the bulk Taylor subtraction

Once the signed retained decomposition identifies its anchored local
polynomial, the next input consists exactly of the irrelevant jet
representative, the on-site difference of the local values, and the
prescribed quartic. This is the algebraic restart.
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem splitModeGen_embedSplitModes (m : ℕ) :
    splitModeGen m ∘ₗ phiEmbedGen ∘ₗ extSiteMap (identityModeProbe m) (identityModeProbe m) =
      (LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) := by
  have hs (a : Fin m) (plus : Bool) :
      splitModeGen m (Pi.single (phiIdx a plus) 1) =
        if plus then whiteVector a else blackVector a := by
    rw [single_eq_basisFun, splitModeGen, Module.Basis.constr_basis]
    have ha : (phiIdx a plus).val < 2 * m := by
      have := a.isLt
      cases plus <;> simp [phiIdx] <;> omega
    have he : (⟨(phiIdx a plus).val / 2, by omega⟩ : Fin m) = a := by
      cases plus <;> apply Fin.ext <;> simp [phiIdx] <;> omega
    rw [dite_eq_left ha, he]
    cases plus <;> simp [phiIdx]
  refine (Pi.basisFun ℂ (Fin (2*m))).ext fun j => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extSiteMap, Module.Basis.constr_basis,
    LinearMap.id_apply, Pi.basisFun_apply]
  by_cases h : j.val < m
  · simp only [h, dite_true, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx, hs, Bool.false_eq_true, ite_false,
      identityModeProbe, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, blackVector]
    rfl
  · simp only [h, dite_false, map_sum, map_smul, phiEmbedGen_phiGen_phiIdx, hs, ite_true,
      identityModeProbe, ite_smul, zero_smul, one_smul, Finset.sum_ite_eq, Finset.mem_univ, whiteVector]
    congr 1
    apply Fin.ext
    simp
    omega

/-- Embedding the split external algebra into the two-block algebra
retains every exterior coefficient. -/
theorem embedSplitModes_injective (m : ℕ) : Function.Injective (embedSplitModes m) := by
  apply Function.LeftInverse.injective (g := ExteriorAlgebra.map (splitModeGen m))
  intro X
  simp only [embedSplitModes, phiEmbed, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    splitModeGen_embedSplitModes, ExteriorAlgebra.map_id, AlgHom.id_apply]

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TwoBlock SiteCluster TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

variable (c0 : ℝ)

/-- The Taylor-site representative of a specified local polynomial.
The sampling cell area is included, as for the prescribed quartic. -/
@[expose] noncomputable def taylorJetLocalPolynomial (L : ℝ) (N : ℕ) (r : LocalValues) :
    Algebra (taylorJetDim N) :=
  ((L : ℂ)/N)^2 •
    (taylorJetLocalQuadratic N r.nu r.grad + r.quartic • taylorJetQuartic N)

/-- The represented local polynomial maps exactly to the two-block
mode polynomial. -/
theorem taylorJetReadout_localPolynomial (L : ℝ) (hL : L ≠ 0) (N : ℕ)
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (r : LocalValues) :
    taylorJetReadout c0 L N (taylorJetLocalPolynomial L N r) =
      localValuesPolynomial c0 L r := by
  have hg (n : ℤ × ℤ) (hn : n ∈ irModes c0 L) :
      2 * |n.1| < N ∧ 2 * |n.2| < N := by
    obtain ⟨h₁, h₂⟩ := hgrid n hn
    exact ⟨by linarith [abs_nonneg n.1], by linarith [abs_nonneg n.2]⟩
  rw [localValuesPolynomial, localQuadratic_eq_taylorJetLocalQuadratic c0 L hL N hN hg,
    localQuartic_eq_taylorJetQuartic c0 L hL N hN hgrid]
  simp only [taylorJetLocalPolynomial, map_smul, map_add, smul_add, smul_smul]
  rw [mul_comm r.quartic]

/-- A projected retained decomposition into a Taylor remainder and a
local polynomial gives the actual input for the next integration after
subtracting the limiting jets. The finite-size correction is the on-site
polynomial of the difference of jets. -/
theorem splitPureLocalStepInput_eq_taylor_of_projected_decomposition
    (P : GMT20Parameters) (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ}
    (hN : 0 < N) (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (I : Algebra (taylorJetDim N)) (r : LocalValues)
    (hI : projectPureLocalModes (lowShellModes c0 L J) (P.pureLocalPotential c0 t J L) =
      projectPureLocalModes (lowShellModes c0 L J)
        (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r)) :
    let s := limitLocalValues c0 (P.pureLocalPotential c0 t J)
    let Y := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N +
      siteRescaleEven ((1 + P.scalarRatio s)⁻¹)
        (I + taylorJetLocalPolynomial L N (localValuesDifference r s))
    restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y) := by
  dsimp only
  let s := limitLocalValues c0 (P.pureLocalPotential c0 t J)
  let S := lowShellModes c0 L J
  let Y := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N +
    siteRescaleEven ((1 + P.scalarRatio s)⁻¹)
      (I + taylorJetLocalPolynomial L N (localValuesDifference r s))
  apply embedSplitModes_injective (irDim c0 L)
  change embedSplitModes (irDim c0 L) (restrictSiteModes S (P.splitPureLocalStepInput c0 t J L)) =
    embedSplitModes (irDim c0 L) (restrictSiteModes S (ExteriorAlgebra.map
      (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
        (taylorJetProbe c0 L N true)) Y))
  rw [← projectPureLocalModes_extSiteMap]
  change projectPureLocalModes S ((t : ℂ) • localQuartic c0 L +
      rescaleEven ((1 + P.scalarRatio s)⁻¹)
        (P.pureLocalPotential c0 t J L - localQuadratic c0 L s.nu s.grad -
          s.quartic • localQuartic c0 L)) =
    projectPureLocalModes S (taylorJetReadout c0 L N Y)
  have hsub : P.pureLocalPotential c0 t J L - localQuadratic c0 L s.nu s.grad -
      s.quartic • localQuartic c0 L =
      P.pureLocalPotential c0 t J L - localValuesPolynomial c0 L s := by
    unfold localValuesPolynomial
    abel
  have hproj : projectPureLocalModes S (P.pureLocalPotential c0 t J L) =
      projectPureLocalModes S (taylorJetReadout c0 L N I) +
        projectPureLocalModes S (localValuesPolynomial c0 L r) := by
    simpa only [map_add] using hI
  rw [hsub]
  simp only [Y, map_add, map_smul, taylorJetReadout_siteRescaleEven,
    taylorJetReadout_localPolynomial c0 L hL.ne' N hN hgrid, localValuesPolynomial_difference,
    projectPureLocalModes_rescaleEven, map_sub, hproj]
  rw [localQuartic_eq_taylorJetQuartic c0 L hL.ne' N hN hgrid, map_smul, smul_smul]
  congr 2
  abel

end TiltedIsing.Impl.Reference.GMT20Parameters

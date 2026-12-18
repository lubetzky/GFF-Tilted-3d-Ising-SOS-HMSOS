-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroJointMajorant
import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
import Mathlib.Tactic

/-! # Joint continuity of the signed first-step sum from common spatial rows -/

public section

namespace TiltedIsing.Impl.RG

open Filter Grassmann Lozenge Dimers
open scoped BigOperators ENNReal Topology Classical

set_option backward.isDefEq.respectTransparency false in
/-- Joint continuity of the entire zero-source first-step coefficient uses a
common summable exterior profile and the common fast envelope. The thin and
fat activities and their rooted summability are discharged for the actual
temperature slice, with a threshold uniform in weight and sector. Step 5 of the proof of Proposition 5.12 [`st:first-trees`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]. -/
theorem coefficientRgFirstStepSignedKernel_continuous_uniform_of_commonRows
    [LinearOrder FieldOccurrence] {I Y : Type*} {C : FirstStepFamilyConstants}
    {Ξ : Type} [TopologicalSpace Ξ]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : I → FirstStepFamilyData Y C) (F : TemperatureIndexedFamily Ξ)
    {c P₀ E a₀ : ℝ}
    (h : CoefficientRgFirstStepSpatialUniformInputs (fun _ : I => C)
      (fun i => freeDimerPressure (K i).weights) c P₀ C.scale C.ordinaryMass E
      a₀ C.externalMass C.rowMass)
    (i₀ : I) (hrow : ∀ i, (K i).envelope = (K i₀).envelope)
    (m : (ℤ × ℤ) → ℝ) (hm : Summable m) (hm₀ : ∀ x, 0 ≤ m x)
    (hprofile : ∀ i y x, firstStepFamilyExternalCommonProfile (K i).weights
      ((K i).externalKernel y) C.externalExponent x ≤ m x)
    {X : Type*} [TopologicalSpace X] (i : X → I) (y : X → Y)
    (hw : Continuous fun t => coefficientRgLiquidWeightCoordinates (K (i t)).weights)
    (hfast : ∀ x, Continuous fun t => (K (i t)).covariance.kernel (y t) x)
    (hext : ∀ x, Continuous fun t => (K (i t)).externalKernel (y t) x) :
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange,
      ∀ ξ : Ξ, ∀ hξ : ξ ∈ (F.slice β).parameterRange,
        ∀ (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
          (S : Finset FieldOccurrence),
          Continuous fun t => movingFirstStepSignedKernel Q (K (i t)) L T c sites (y t) S := by
  classical
  obtain ⟨u, a, H, hu, ha, hae, ha₁, _, L₀, T₀, _, hrows, hdom⟩ :=
    coefficientRgCanonicalDomination_slice_uniform_of_inputs_and_externalInputs
      hexistence hparity K F h
  let k := firstStepFamilyEndpointEdges (K i₀) (2 * a)
  have hk (j : I) (x y : HexVertex) :
      firstStepFamilyEndpointEdges (K j) (2 * a) x y = k x y := by
    simp only [k, firstStepFamilyEndpointEdges, firstStepFamilyPatchEdges, hrow j]
  have hG : 0 < 8 * C.rowMass := by positivity [C.rowMass_pos]
  have hP : 0 < P₀ / 2 := half_pos h.numerical.pressure_pos
  filter_upwards [hdom, firstTreeAdmissiblePatternSeries_small_of_row F.bulkDiagonal H
    (P₀ / 2) hP k (8 * C.rowMass) hG (hrows i₀) 1 zero_lt_one] with β hβdom hβroot
  intro hβ ξ hξ Q L T sites S
  let thin := firstTreeThinPatternActivity F.bulkDiagonal β H
  let fat := firstTreeFatPatternActivity F.bulkDiagonal β ξ (P₀ / 2)
  let activity (p : FirstTreeCanonicalInput) : ℝ≥0∞ := Bool.recOn p.2 (thin p.1) (fat p.1)
  have hroot (x : HexVertex) :
      firstTreePatternSeries
        (fun p : FirstTreeCanonicalInput =>
          (rgPlanarPatternSupportFinset p.1).image firstTreePatchVertexEquiv)
        activity k x ≤ ENNReal.ofReal 1 :=
    (firstTreeCanonicalPatternSeries_le activity F.bulkDiagonal β H ξ (P₀ / 2)
      (fun _ => le_rfl) (fun _ => le_rfl) k x).trans
      (hβroot (F.bulkDiagonal_mem_betaRange hβ) ξ (F.mem_parameterRange_of_slice hξ) x)
  apply coefficientRgFirstStepSignedKernel_continuous_of_jointRows_and_majorant
    Q K i y hw hfast hext L T c sites S
  intro hS
  let d := firstTreeSupportWindowSize sites S
  let site := firstTreeWindowSite sites d
  let U := firstTreeWindowLabels sites d S
  have hU : U.Nonempty := by
    have himage : U.image (firstTreeWindowOutput sites d) = S :=
      firstTreeWindowLabels_image sites d S (firstTreePhysicalSupport_subset_window sites S hS.2)
    exact Finset.image_nonempty.mp (himage ▸ hS.1)
  obtain ⟨root, hrootU⟩ := hU
  let p := firstTreeOutputCoordinate site root
  let leg := fun x : HexVertex => ENNReal.ofReal (Real.exp (2 * a) * m (x.1 - p))
  have hm' : Summable fun z : ℤ × ℤ => Real.exp (2 * a) * m (z - p) :=
    (hm.comp_injective (Equiv.subRight p).injective).mul_left _
  have hleg : (∑' x, leg x) ≠ ⊤ := by
    change (∑' x : (ℤ × ℤ) × Bool, leg x) ≠ ⊤
    rw [ENNReal.tsum_prod']
    have he (z : ℤ × ℤ) : (∑' b : Bool, leg (z, b)) =
        2 * ENNReal.ofReal (Real.exp (2 * a) * m (z - p)) := by
      simp [leg, tsum_fintype, two_mul]
    simp_rw [he, ENNReal.tsum_mul_left]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (Real.exp_pos _).le (hm₀ _)) hm']
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  obtain ⟨M, hM, hbound⟩ := coefficientRgFirstStepSignedTerm_majorant_of_rootedBounds
    Q K L₀ T₀ L T ha.le ha₁ h.degree_nonneg hu (fun j => hae.trans (h.external_exponent j))
    site (fun j k he => Fin.ext (sites.injective he)) (fun _ => 0) root U hrootU
    activity k leg (ENNReal.ofReal 1) ENNReal.ofReal_ne_top
    (firstStepFamilyEndpointEdges_symm (K i₀) (2 * a)) hroot hleg
    (fun j x z => (hk j x z).le)
    (fun j y x => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hprofile j y (x.1 - p))
      (Real.exp_pos _).le)) (by
      intro j y W B hgram
      obtain ⟨hdet, hthin, hfat⟩ := hβdom hβ ξ hξ Q j y W B hgram 1 (fun _ => norm_one)
      refine ⟨hdet, ?_⟩
      rintro ⟨input, tag⟩
      cases tag
      · exact hthin input
      · exact hfat input)
  exact ⟨M, hM, fun t term => hbound (i t) (y t) term⟩

end TiltedIsing.Impl.RG

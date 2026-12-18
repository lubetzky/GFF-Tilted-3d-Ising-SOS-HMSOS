-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalReceivingColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionLiftedForest
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightFirstShellCompensation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OuterLiftedSiteWord
import Mathlib.Tactic

/-! # Explicit bound of the principal receiving legs

The in-section part of a lifted receiving column is the site line times a geometric series whose
ratio is the row mass `q` of the rescaled section insertion; the test enters through the normalized
emission bound, uniformly in the test label and the test site. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The powers of the section insertion applied to a normalized test vector are bounded
geometrically at a position of jet order zero. -/
theorem uvPrincipalSectionPower_norm_le
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ P.s0.val Ci Cg)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (black : Bool) (v : Fin m → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ a, ‖((P.s0.val : ℂ) ^ (ix a).1.2.order)⁻¹ * v a‖ ≤ B)
    (k : ℕ) (l : Fin m) (hl : (ix l).1.2.order = 0) :
    let K := physicalT3NeumannInsertion (vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix)
      (vacuumPlanarSpatial_windowCompensator P V ix) black
    ‖((K ^ k) *ᵥ v) l‖ ≤ B * (6 * Fintype.card JetLeg * Ci * ‖P.y‖) ^ k := by
  intro K
  let d (i : Fin m) : ℂ := (P.s0.val : ℂ) ^ (ix i).1.2.order
  let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
  let J := vacuumPlanarSpatial_windowCompensator P V ix
  let D := Matrix.diagonal d
  let D' := Matrix.diagonal (fun i => (d i)⁻¹)
  let K' := physicalT3NeumannInsertion (D' * C * D') (D * J * D) black
  let q := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
  have hd (a : Fin m) : d a ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr P.s0.property.ne')
  have hi : d l = 1 := by
    change ((P.s0.val : ℂ)) ^ (ix l).1.2.order = 1
    rw [hl, pow_zero]
  have hq : 0 ≤ q := by dsimp only [q]; positivity [H.line_pos]
  have hrows : ∀ i, ∑ l, ‖K' i l‖ ≤ q := by
    simpa only [firstIntegrationSpatialWeight, zero_mul, Real.exp_zero, one_mul] using
      uvPrincipalReceivingInsertion_rowMass_of_control P O H
        (show 0 ≤ (0 : ℝ) from le_rfl) (by simpa using mul_nonneg H.kappa_nonneg (Real.sqrt_nonneg P.s0.val))
        ix black
  rw [show ((K^k) *ᵥ v) l = ((K'^k) *ᵥ (D' *ᵥ v)) l from
    uvPrincipalReceivingPower_mulVec_eq_rescaled d hd C J black v k l hi]
  exact uvPrincipalReceivingPower_norm_le_of_rowMass K' (D' *ᵥ v) hq hB hrows
    (fun a => by simpa only [D', Matrix.mulVec_diagonal] using hv a) k l

/-- The absolute site phase of the original flavor twists has unit modulus. -/
theorem uvPrincipal_absoluteSitePhase_norm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (α : Fin 4) (x : ℤ × ℤ) : ‖absoluteSitePhase (G.flavorTwist O) α x‖ = 1 := by
  have h : ‖(G.flavorTwist O) (infraredLabelFlavor α) x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p _
      (fun x => by simp [torusFirstStepOrientationCharacter_norm]) _ x
  unfold absoluteSitePhase
  split_ifs <;> simp [h]

/-- The in-section term of a lifted receiving column is bounded by its site line times the
geometric bound of the section powers, uniformly in the section, the test label and the test
site. -/
theorem uvTaggedLiftedReceivingTerms_fst_norm_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ (sourceFastSetup S.family S.member).s0.val Ci Cg)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (black : Bool) (ω : Fin 2) (χ : Q[T]) (k : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    let P := sourceFastSetup S.family S.member
    let B := (2 * max 1 ‖jetAdaptedMomentumInverse O‖) ^ 2
    let qq := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    ‖(uvTaggedLiftedReceivingTerms G S O cut r root i q γ black ω χ k ix).1‖ ≤
      ‖physicalT3OuterSiteLine cut G.twist r (if black then 1 else 0)
        (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
        (physicalT3UVMatchedSiteLift T root q) γ‖ * (B * qq ^ k) := by
  intro P B qq
  have hB : 0 ≤ B := sq_nonneg _
  have hq : 0 ≤ qq := by dsimp only [qq]; positivity [H.line_pos]
  unfold uvTaggedLiftedReceivingTerms
  dsimp only
  by_cases hp : torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T
      (if black then 1 else 0) (physicalT3UVMatchedSiteLift T root)
      (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V
  · rw [dite_eq_left hp]
    dsimp only
    have hsl := physicalT3_outerSiteLine_eq_lifted cut G.twist r (if black then 1 else 0)
      (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
      (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root) (q, γ)
    rw [norm_mul, norm_mul, norm_inv, uvPrincipal_absoluteSitePhase_norm, inv_one, one_mul]
    change _ ≤ ‖physicalT3OuterSiteLine cut G.twist r (if black then 1 else 0)
      (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
      (physicalT3UVMatchedSiteLift T root q) γ‖ * _
    rw [hsl]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    let α := if black then jetBlackLabel ω else jetWhiteLabel ω
    let u : Fin 4 → JetLeg × Q[T] := fun _ => ((α, JetMultiIndex.zero), χ)
    have hv := uvPrincipalReceivingTest_norm_le_on_chart G S O hO ix u 0
    refine uvPrincipalSectionPower_norm_le P O H ix black _ hB (fun a => hv a) k _ ?_
    simp [JetMultiIndex.order, JetMultiIndex.zero]
  · rw [dite_eq_right hp]
    simp only [norm_zero]
    positivity

/-- The value of a compensator jet at a point is the finite power sum of its coefficients. -/
theorem uvCompensatorJet_eval (n : ℕ) (c : ℕ → ℂ) (t : ℂ) :
    (uvCompensatorJet n c).eval t = ∑ k ∈ Finset.range (n + 1), c k * t ^ k := by
  unfold uvCompensatorJet
  rw [Polynomial.eval_finsetSum, Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [dite_eq_left (Finset.mem_range.mp hk), Polynomial.eval_monomial]

/-- The in-section column of a lifted receiving address has the weighted coefficient mass of the
site line times a geometric series, for every radius `R` with `R q < 1`. -/
theorem uvTaggedLiftedReceivingJets_fst_weightedMass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ (sourceFastSetup S.family S.member).s0.val Ci Cg)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) {R : ℝ} (hR : 0 ≤ R) :
    let P := sourceFastSetup S.family S.member
    let B := (2 * max 1 ‖jetAdaptedMomentumInverse O‖) ^ 2
    let qq := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    R * qq < 1 →
    ∑ k ∈ Finset.range (n + 1), R ^ k *
        ‖((uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1).coeff k‖ ≤
      ‖physicalT3OuterSiteLine cut G.twist r c
        (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
        (physicalT3UVMatchedSiteLift T root q) γ‖ * (B * (1 - R * qq)⁻¹) := by
  intro P B qq hRq
  have hB : 0 ≤ B := sq_nonneg _
  have hq : 0 ≤ qq := by dsimp only [qq]; positivity [H.line_pos]
  have hsl : 0 ≤ ‖physicalT3OuterSiteLine cut G.twist r c
      (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
      (physicalT3UVMatchedSiteLift T root q) γ‖ := norm_nonneg _
  have hgeo : (∑ k ∈ Finset.range (n + 1), (R * qq) ^ k) ≤ (1 - R * qq)⁻¹ := by
    rw [← tsum_geometric_of_lt_one (mul_nonneg hR hq) hRq]
    exact (summable_geometric_of_lt_one (mul_nonneg hR hq) hRq).sum_le_tsum _
      (fun _ _ => pow_nonneg (mul_nonneg hR hq) _)
  have hinv : 0 ≤ (1 - R * qq)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hRq.le)
  by_cases hmatch : torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T c
      (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V ∧
      α = (if decide (c = 1) then jetBlackLabel (infraredLabelFlavor α)
        else jetWhiteLabel (infraredLabelFlavor α))
  · have hL : (uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1 =
        uvCompensatorJet n (fun k => (uvTaggedLiftedReceivingTerms G S O cut r root i q γ
          (decide (c = 1)) (infraredLabelFlavor α) χ k ix).1) := by
      simp only [uvTaggedLiftedReceivingJets]
      rw [ite_eq_left hmatch]
    have hcolour : (if decide (c = 1) then (1 : Fin 2) else 0) = c := by
      fin_cases c <;> rfl
    rw [hL]
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), R ^ k * (‖physicalT3OuterSiteLine cut G.twist r c
          (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
          (physicalT3UVMatchedSiteLift T root q) γ‖ * (B * qq ^ k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [uvCompensatorJet_coeff n _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR _)
        have h := uvTaggedLiftedReceivingTerms_fst_norm_le G S O hO H cut r root i q γ
          (decide (c = 1)) (infraredLabelFlavor α) χ k ix
        rw [hcolour] at h
        exact h
      _ = (‖physicalT3OuterSiteLine cut G.twist r c
          (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
          (physicalT3UVMatchedSiteLift T root q) γ‖ * B) * ∑ k ∈ Finset.range (n + 1), (R * qq) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow]
        ring
      _ ≤ _ := by
        calc _ ≤ (‖physicalT3OuterSiteLine cut G.twist r c
              (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
              (physicalT3UVMatchedSiteLift T root q) γ‖ * B) * (1 - R * qq)⁻¹ :=
              mul_le_mul_of_nonneg_left hgeo (mul_nonneg hsl hB)
          _ = _ := by ring
  · have hL : (uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1 = 0 := by
      simp only [uvTaggedLiftedReceivingJets]
      rw [ite_eq_right hmatch]
    rw [hL]
    simp only [Polynomial.coeff_zero, norm_zero, mul_zero, Finset.sum_const_zero]
    positivity

/-- A compensator jet has degree at most its truncation order. -/
theorem uvCompensatorJet_natDegree_le (n : ℕ) (c : ℕ → ℂ) :
    (uvCompensatorJet n c).natDegree ≤ n := by
  unfold uvCompensatorJet
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp k.isLt)

/-- On a matching retained address the in-section column is the compensator jet of its terms. -/
theorem uvTaggedLiftedReceivingJets_fst_eq_of_match
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hmatch : torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T c
      (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V ∧
      α = (if decide (c = 1) then jetBlackLabel (infraredLabelFlavor α)
        else jetWhiteLabel (infraredLabelFlavor α))) :
    (uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1 =
      uvCompensatorJet n (fun k => (uvTaggedLiftedReceivingTerms G S O cut r root i q γ
        (decide (c = 1)) (infraredLabelFlavor α) χ k ix).1) := by
  simp only [uvTaggedLiftedReceivingJets]
  rw [ite_eq_left hmatch]

/-- Off the matching retained addresses the in-section column vanishes. -/
theorem uvTaggedLiftedReceivingJets_fst_eq_zero_of_not
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (hmatch : ¬ (torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T c
      (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V ∧
      α = (if decide (c = 1) then jetBlackLabel (infraredLabelFlavor α)
        else jetWhiteLabel (infraredLabelFlavor α)))) :
    (uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1 = 0 := by
  simp only [uvTaggedLiftedReceivingJets]
  rw [ite_eq_right hmatch]

/-- The in-section column has degree at most the truncation order. -/
theorem uvTaggedLiftedReceivingJets_fst_natDegree_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) :
    ((uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1).natDegree ≤ n := by
  by_cases hmatch : torusFirstStepModeCoordinates (physicalT3OuterSiteLiftEquiv T c
      (physicalT3UVMatchedSiteLift T root) (physicalT3_uvMatchedSiteLift_project T root) (q, γ)) ∈ V ∧
      α = (if decide (c = 1) then jetBlackLabel (infraredLabelFlavor α)
        else jetWhiteLabel (infraredLabelFlavor α))
  · rw [uvTaggedLiftedReceivingJets_fst_eq_of_match G S O cut r root i q γ c α χ n ix hmatch]
    exact uvCompensatorJet_natDegree_le _ _
  · rw [uvTaggedLiftedReceivingJets_fst_eq_zero_of_not G S O cut r root i q γ c α χ n ix hmatch]
    simp

/-- The value of the in-section column at a point of the compensator disc. -/
theorem uvTaggedLiftedReceivingJets_fst_eval_norm_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ (sourceFastSetup S.family S.member).s0.val Ci Cg)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin (Fintype.card X[T])) (q : X[T]) (γ : Γ[T])
    (c : Fin 2) (α : Fin 4) (χ : Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (t : ℂ) {R : ℝ} (htR : ‖t‖ ≤ R) :
    let P := sourceFastSetup S.family S.member
    let B := (2 * max 1 ‖jetAdaptedMomentumInverse O‖) ^ 2
    let qq := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    R * qq < 1 →
    ‖((uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1).eval t‖ ≤
      ‖physicalT3OuterSiteLine cut G.twist r c
        (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T i))
        (physicalT3UVMatchedSiteLift T root q) γ‖ * (B * (1 - R * qq)⁻¹) := by
  intro P B qq hRq
  have hR : 0 ≤ R := (norm_nonneg t).trans htR
  refine le_trans ?_ (uvTaggedLiftedReceivingJets_fst_weightedMass_le G S O hO H cut r root i q γ c α
    χ n ix hR hRq)
  set L := (uvTaggedLiftedReceivingJets G S O cut r root i q γ c α χ n ix).1 with hLdef
  have hdeg : L.natDegree < n + 1 :=
    Nat.lt_succ_of_le (uvTaggedLiftedReceivingJets_fst_natDegree_le G S O cut r root i q γ c α χ n ix)
  rw [Polynomial.eval_eq_sum_range' hdeg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) htR k) le_rfl (norm_nonneg _)
    (pow_nonneg hR _)

/-- A signed product of polynomials whose values at a point are bounded has the product of the
bounds. -/
theorem uvPrincipalLegs_eval_norm_le {ι : Type*} [Fintype ι] (P : ι → Polynomial ℂ) (w : ι → ℝ)
    (sgn : ℂ) (hsgn : ‖sgn‖ = 1) (t : ℂ) (h : ∀ j, ‖(P j).eval t‖ ≤ w j) :
    ‖(Polynomial.C sgn * ∏ j, P j).eval t‖ ≤ ∏ j, w j := by
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, norm_mul, norm_prod, hsgn,
    one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => h j

/-- Four principal legs of one quartet address on the circle `‖t‖ ≤ 3/2`: the signed product is
bounded by the product of the four site lines times `(2 B)^4`, uniformly in the section, the
addresses, the test labels, the test sites and the truncation order. The only smallness used is
`(3/2) q ≤ 1/2` for the section ratio `q`. -/
theorem uvQuartetPrincipalLegs_eval_norm_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {κ Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ (sourceFastSetup S.family S.member).s0.val Ci Cg)
    (cut : TorusFirstStepCutoff) (r : ℝ) (root : HexCoord)
    (i : Fin 4 → Fin (Fintype.card X[T])) (q : Fin 4 → X[T]) (γ : Fin 4 → Γ[T])
    (c : Fin 4 → Fin 2) (α : Fin 4 → Fin 4) (χ : Fin 4 → Q[T]) (n : ℕ)
    {V : Finset Pt} {m : ℕ} (ix : Fin m ≃ JetLeg × V) (sgn : ℂ) (hsgn : ‖sgn‖ = 1)
    (t : ℂ) (ht : ‖t‖ ≤ 3 / 2) :
    let P := sourceFastSetup S.family S.member
    let B := (2 * max 1 ‖jetAdaptedMomentumInverse O‖) ^ 2
    let qq := 6 * Fintype.card JetLeg * Ci * ‖P.y‖
    (3 / 2 : ℝ) * qq ≤ 1 / 2 →
    ‖(Polynomial.C sgn * ∏ j : Fin 4,
        (uvTaggedLiftedReceivingJets G S O cut r root (i j) (q j) (γ j) (c j) (α j) (χ j) n ix).1
      ).eval t‖ ≤
      (∏ j : Fin 4, ‖physicalT3OuterSiteLine cut G.twist r (c j)
        (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T (i j)))
        (physicalT3UVMatchedSiteLift T root (q j)) (γ j)‖) * (2 * B) ^ 4 := by
  intro P B qq hqq
  have hq : 0 ≤ qq := by dsimp only [qq]; positivity [H.line_pos]
  have hlt : (3 / 2 : ℝ) * qq < 1 := by linarith
  have hinv : (1 - (3 / 2 : ℝ) * qq)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hB : 0 ≤ B := sq_nonneg _
  refine (uvPrincipalLegs_eval_norm_le _ (fun j => ‖physicalT3OuterSiteLine cut G.twist r (c j)
    (physicalT3UVMatchedSiteLift T root (rgBerezinCoordinateIndex T (i j)))
    (physicalT3UVMatchedSiteLift T root (q j)) (γ j)‖ * (2 * B)) sgn hsgn t fun j => ?_).trans_eq ?_
  · refine (uvTaggedLiftedReceivingJets_fst_eval_norm_le G S O hO H cut r root (i j) (q j) (γ j)
      (c j) (α j) (χ j) n ix t ht hlt).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left hinv hB |>.trans_eq (by ring)
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The fourth power of the uniform bound of the principal legs of one adapted cutoff. -/
@[expose] noncomputable def uvPrincipalLegConstant (O : AdaptedInfraredCutoffData) : ℝ :=
  (2 * (2 * max 1 ‖jetAdaptedMomentumInverse O‖) ^ 2) ^ 4

theorem uvPrincipalLegConstant_nonneg (O : AdaptedInfraredCutoffData) :
    0 ≤ uvPrincipalLegConstant O := by
  unfold uvPrincipalLegConstant
  positivity

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor


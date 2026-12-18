-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordVacuumOrderSums
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTorusVacuumReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordTorusSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffAnalytic
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Tactic

/-! # The all-word signed vacuum difference on the physical torus -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach NNReal Topology

private theorem allWord_permAverage_norm_le
    (n : ℕ) (f : Equiv.Perm (Fin n) → ℂ) {B : ℝ} (hnorm : ∀ π, ‖f π‖ ≤ B) :
    ‖(n.factorial : ℂ)⁻¹ * ∑ π, f π‖ ≤ B := by
  have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hp]
  calc
    ‖∑ π, f π‖ ≤ ∑ π, ‖f π‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Equiv.Perm (Fin n), B := Finset.sum_le_sum (fun π _ => hnorm π)
    _ = (n.factorial : ℝ) * B := by
      simp [Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

/-- The signed complete split series compares the physical torus readout
with the symmetrized planar image sums. The nonprincipal vacuum images
have a separate geometric bound at the same winding rate. -/
theorem physicalVacuumTreeSplitCutoff_allWordAcceptance_of_memberMass
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (himage : ∀ j : Fin 2, ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    (hJet : ∀ j i, physicalTorusUVJetFactor G S O j i ≠ 0)
    (fast : Fin 2 → ℝ × ℝ → ℂ)
    (hFast : ∀ j, physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j =
      torusFirstTreesMovingSiteCovariance T G.twist (fast j))
    {E : Finset CoefficientRgEdge} (m : ℕ) (w : Fin (m+1) → E) (v : JetFlowLocalVector)
    (U : SourceWord → Raw) (g : JetKernelOneStepPairingData (physicalKernelChart (movingNativeChart O) false).p)
    {B L R C D₁ rate s₀ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hR : 0 < R)
    (hC : 0 ≤ C) (hD : 0 ≤ D₁) (hPack : (L * E.card) * E.card * R ≤ 1/2)
    {Rv : ℝ≥0} (hRv : 0 < Rv) (Bv : ℝ) :

    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E
    let aug := grassmannScalarPart G.modes
    let M X := physicalTorusFirstShellMoment G (movingNativeChart O) v (Z X)
    let ratio X := aug (M X) / aug (Z X)
    let torus (e : Fin (m+1) → E) :=
      coefficientRgSourceTaylorReadout (fun X => Complex.log (ratio X / ratio 0)) e
    let bare (e : Fin (m+1) → E) (j : Fin 2) :=
      physicalVacuumPositivePlanarCutoffOrder D β ξ hT cut S O e j
    let Γ := Fin m → rgPeriodLattice T.basis
    let image (e : Fin (m+1) → E) (γ : Γ) :=
      connectedScalar g U (List.ofFn (vacuumLiftedSourceEdge T (Subtype.val ∘ e) γ))
    let plane (e : Fin (m+1) → E) := ∑' γ, image e γ
    let principal := ((m+1).factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m+1)), image (w ∘ π) 0
    let tail (e : Fin (m+1) → E) := ∑' γ : {γ : Γ // γ ≠ 0}, image e γ.val
    let defect := torus w - ((m+1).factorial : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin (m+1)), plane (w ∘ π)
    let decay := Real.exp (-rate * Real.sqrt ((T.scale : ℝ) * s₀))
    let coeff (n : ℕ) (e : Fin (n+1) → E) (z : Σ k, PhysicalVacuumTreeSplitCutoffIndex D hT e k) :=
      physicalVacuumTreeSplitCutoffRow D β ξ hT G cut S O r e z.2
    let row (z : PhysicalVacuumTreeSplitCutoffSeriesIndex D hT E) :=
      physicalVacuumTreeSplitCutoffTerm D β ξ hT G cut S O r z.2.1 z.2.2.2
    let read z := coefficientRgSourceTaylorReadout (row z) w
    aug (Z 0) ≠ 0 → aug (M 0) ≠ 0 →
    (∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ (Rv : ℝ) → ∀ j,
      Summable (fun k => ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ∧
      (∑' k, ‖physicalTorusUVSiteLogOrder D β ξ hT G S O cut r G.sites X j k‖) ≤ Bv) →
    (∀ (e : Fin (m+1) → E) (j : Fin 2),
      Summable (fun i : Σ k, VacuumPositivePlanarCutoffHistory T (Subtype.val ∘ e) k =>
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        i.2.1 i.2.2.1 i.2.2.2 j‖)) →
    (∀ e, HasSum (fun k => bare e 1 k - bare e 0 k) (plane e)) →
    (∀ n e, Summable (fun z => ‖coeff n e z‖) ∧ (∑' z, ‖coeff n e z‖) ≤ (B*decay)*L^(n+1)) →
    (∀ e, Summable (fun γ : Γ => ‖image e γ‖) ∧
      Summable (fun γ : {γ : Γ // γ ≠ 0} => ‖image e γ.val‖) ∧
      (∑' γ : {γ : Γ // γ ≠ 0}, ‖image e γ.val‖) ≤ C*D₁^(m+1)*decay) →
    (∀ X ∈ Metric.ball 0 R, Summable (fun z => ‖row z X‖) ∧ (∑' z, ‖row z X‖) ≤ 2*(B*decay)) ∧
    Summable (fun z => ‖read z‖) ∧ (∑' z, ‖read z‖) ≤ (B*decay)*(L*E.card)^(m+1) ∧
    HasSum read defect ∧ coefficientRgSourceTaylorReadout (fun X => ∑' z, row z X) w = defect ∧
    ‖torus w - principal‖ ≤ (B*(L*E.card)^(m+1)+C*D₁^(m+1))*decay := by
  intro Z aug M ratio torus bare Γ image plane principal tail defect decay coeff row read
    hNZ₀ hNZ₁ hDisc hBare hPlane hWord hBulk
  have hZ := physicalTorusCompensatedUVPolynomial_analyticAt D β ξ hT G S O cut r G.sites E 0
  have hAnalytic : AnalyticAt ℂ (fun X => Complex.log (ratio X / ratio 0)) 0 :=
    (physicalTorusRegularReadouts_of_vacua G (movingNativeChart O) v Z hZ hNZ₀ hNZ₁).2.2
  have hSym (π : Equiv.Perm (Fin (m+1))) : torus (w ∘ π) = torus w := by
    unfold torus coefficientRgSourceTaylorReadout
    exact congrArg (((m+1).factorial : ℂ)⁻¹ * ·)
      (hAnalytic.contDiffAt.iteratedFDeriv_comp_perm (fun i => Pi.single (w i) 1) π)
  have hOrder (e : Fin (m+1) → E) : HasSum (coeff m e) (torus e - plane e) := by
    have ht := physicalTorusNativeVacuum_allWord_hasSum_siteOrders_of_discMass D β ξ hT G S O
      cut r G.sites v m e hJet fast hFast hRv Bv hDisc
    exact physicalVacuumTreeSplitCutoff_allWord_hasSum_of_jointMass D β hβ ξ hξ
      hT G cut hy₀ hy₁ hy₂ S O r himage e v U g (hBare e) ht (hPlane e) (hWord m e).1
  have hBD : 0 ≤ B*decay := mul_nonneg hB (Real.exp_nonneg _)
  have h := physicalAllWordSplit_hasSum_of_ordered_defect_sums coeff hBD hL hR hPack hWord
    m w torus plane hSym hOrder
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,?_⟩
  have hMain (e : Fin (m+1) → E) : plane e = image e 0 + tail e := by
    obtain ⟨hAbs,_,_⟩ := hBulk e
    have hzero : (∑' γ : ({0} : Set Γ), image e γ.val) = image e 0 := by simp
    calc
      plane e = (∑' γ : ({0} : Set Γ), image e γ.val) + tail e :=
        (hAbs.of_norm.tsum_subtype_add_tsum_subtype_compl ({0} : Set Γ)).symm
      _ = _ := by rw [hzero]
  have hEq : torus w - principal = defect +
      ((m+1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (m+1)), tail (w ∘ π) := by
    unfold principal defect
    simp_rw [hMain,Finset.sum_add_distrib,mul_add]
    ring
  have hDef : ‖defect‖ ≤ (B*decay)*(L*E.card)^(m+1) := by
    have hs : HasSum read defect := h.2.2.2.1
    rw [← hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm h.2.1).trans h.2.2.1
  have hTail (e : Fin (m+1) → E) : ‖tail e‖ ≤ C*D₁^(m+1)*decay :=
    (norm_tsum_le_tsum_norm (hBulk e).2.1).trans (hBulk e).2.2
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hDef
    (allWord_permAverage_norm_le _ _ (fun π => hTail (w ∘ π)))).trans_eq (by ring))

end TiltedIsing.Impl.RG.Packet3


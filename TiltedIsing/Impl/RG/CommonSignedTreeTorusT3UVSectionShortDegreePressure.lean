-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionShortDegreeCofactor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortResidualColumns
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVShortPatchActivity
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePatch
import Mathlib.Tactic

/-! # The projected pressure price of the mixed short residual changes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped InnerProductSpace

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- Charge every grouped short residual column of the original empty-word
native quartet against the thin and fat pressure patches of its labelled
owners. The principal selected lines and `1/(k+1)!` remain in the bound.
One extra degree reserve per owner absorbs the square of the number of
residual rows and columns. -/
theorem physicalT3_uvTuple_shortResidualChanges_le_of_projectedPressure_allDegrees
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m₀ : ℕ} (h : PhysicalTorusOuterHistory J[T,E] (k+1) m₀)
    (hdegree : 0 < physicalT3OuterEmittedDegree h)
    (P' : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P' v).support : Set HexVertex))
    (hp : ∀ v, (h.1 v).map id Subtype.val = (P' v).project T (hi v))
    (o : X[T] → HexCoord) (ho : ∀ z, (o z : X[T]) = z)
    (hlift : ∀ v x, x ∈ (P' v).support → o (x.1 : X[T]) = x.1)
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η a M A₀ : ℝ} (hη : 0 < η) (ha : 0 ≤ a) (hM : 0 ≤ M) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U W : HexCoord → K) (hU : ∀ a, ‖U a‖ ≤ η/4) (hW : ∀ a, ‖W a‖ ≤ η/4)
    (hplane : ∀ x z, (∑ l : Fin 3, rgBerezinLiquidEdgeWeight w l * G.twist l *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset l) z 0) =
        (if x = z then 1 else 0) + ⟪U x,W z⟫_ℂ) :
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card X[T] : ℝ)⁻¹ * ∑ χ : χs, ‖(fun k => kasteleynSymbol w k * symbol k - 1)
      (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable (fun x => ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) →
    (∑' x, ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖) ≤ M →
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords h.1)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (physicalTorusOuterWords h.1))
      (firstTreeBalancedRoleEnum role h.2.1.property)
    let l := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.2.1.property
    let m := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.2.1.property
    let tree := h.2.2.1.val
    let hist := h.2.2.2.1.val
    let n := firstTreeRoleCount role .fastBlack - tree.toList.length
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let lift i := o (rgBerezinCoordinateIndex T i)
    let P : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ :=
      fun a k => physicalVacuumNativeSiteImage S O 0 (lift a) (lift k) 0
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (P' v)
    let det v tag := ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (P' v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT w G.twist tag (h.1 v)
    let cost v tag := Real.exp (3*η*(patch v tag).1) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    let mass (x : HexCoord) := firstIntegrationSpatialWeight a x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    Summable mass →
    (∀ i j : Fin n, HasSum (physicalVacuumNativeSiteImage S O 0
      (lift (l (contractionResidualBlack hist i))) (lift (m (contractionResidualWhite hist j))))
      (C (l (contractionResidualBlack hist i)) (m (contractionResidualWhite hist j)))) →
    (∀ i j : Fin n,
      let t := torusFirstStepModeCoordinates (lift (l (contractionResidualBlack hist i))) -
        torusFirstStepModeCoordinates (lift (m (contractionResidualWhite hist j)))
      momentumNorm (t.1, t.2) ≤ vacuumTreeSystole T / 4) →
    let amp v := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E 0) (h.1 v)
    let sign := ((k+1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign hist : ℂ)
    let row (j : Fin n) := outerBBFFirstChange tree f.blackVertex f.whiteVertex hist sign amp amp
      (C.submatrix l m) (P.submatrix l m) (.inr (.inr j))
    ∀ B : Finset (Fin n),
      (∑ j ∈ B, ‖row j‖) ≤
      Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (P.submatrix l m) hist‖ *
          ((2 / η^2) * (∑' x, mass x) *
            (4 * Real.exp 4)^(k + physicalT3OuterEmittedDegree h / 2 + 1) *
            ∏ v, ∑ tag, coeff v tag / det v tag * cost v tag)) := by
  intro symbol χs hSpec hRest hsum hmass label role f l m tree hist n C lift P
    patch det coeff cost mass hdet hMass hC hClose amp sign row B
  let band := 1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M)
  let decay := Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4))
  let residual := ∑ j ∈ B, ‖shellResidualColumnIntegral tree f.blackVertex f.whiteVertex hist
    (C.submatrix l m) (P.submatrix l m) j‖
  let pressure := (2 / η^2) * (∑' x, mass x) *
    (4 * Real.exp 4)^(k + physicalT3OuterEmittedDegree h / 2 + 1)
  have hmass₀ : 0 ≤ ∑' x, mass x := tsum_nonneg fun _ =>
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hpressure : 0 ≤ pressure := by dsimp only [pressure]; positivity
  have hpatch (tag : Fin (k+1) → Bool) :
      residual * (∏ v, det v (tag v)) ≤ (decay * pressure) * ∏ v, cost v (tag v) := by
    let pairs := ∑ v, (patch v (tag v)).1
    let missing := ∑ v, Fintype.card (patch v (tag v)).2.2.Residual
    let exponent := k + physicalT3OuterEmittedDegree h / 2 + 1
    let bound := (Real.exp (2*η*pairs) * band^missing) * Real.exp (4 * exponent) * (4 : ℝ)^exponent
    have hbound : 0 ≤ bound := by dsimp only [bound, band]; positivity
    have hcof := physicalT3_uvTupleShortCofactor_le_of_projectedStencils_allDegrees
      G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr h hdegree P' hi hp o ho hlift
      L Pmatch tag hy₀ hy₁ hy₂ hη hM hA₀ hA₀η U W hU hW hplane hSpec hRest hsum hmass
    have hD : 0 ≤ ∏ v, det v (tag v) := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hcols := physicalT3_uvShortResidualChanges_mass_le_of_cofactorCaps
      S O 0 tree h.2.2.1.property f.blackVertex f.whiteVertex hist (C.submatrix l m)
      (lift ∘ l) (lift ∘ m) ha hD hbound hMass hC hClose hcof B
    exact hcols.trans (by
      have hpairs : n ≤ pairs := by
        obtain ⟨white, _, _, _, _⟩ :=
          physicalT3_uvProjectedPatch_pairedSlots h P' hi hp o hlift L Pmatch tag
        refine (Nat.sub_le _ _).trans ?_
        simpa only [Fintype.card_fin, Fintype.card_sigma, pairs, patch] using
          Fintype.card_le_of_injective white white.injective
      have hsq : (n : ℝ)^2 ≤ (2 / η^2) * Real.exp (η*pairs) := by
        have hh := Real.pow_div_factorial_le_exp (η * (pairs : ℝ)) (by positivity) 2
        norm_num at hh
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (pow_pos hη 2)).2
        calc
          (n : ℝ)^2 * η^2 ≤ (pairs : ℝ)^2 * η^2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hpairs) 2)
              (by positivity)
          _ = (η * (pairs : ℝ))^2 := by ring
          _ ≤ _ := by linarith only [hh]
      change decay * ((n : ℝ)^2 * bound * ∑' x, mass x) ≤ _
      rw [mul_assoc decay pressure]
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ decay from Real.exp_nonneg _)
      calc
        _ ≤ ((2 / η^2) * Real.exp (η*pairs)) * bound * ∑' x, mass x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hbound) hmass₀
        _ = pressure * ∏ v, cost v (tag v) := by
          have hcost : (∏ v, cost v (tag v)) = Real.exp (3*η*pairs) * band^missing := by
            simp only [cost, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum,
              pairs, Nat.cast_sum, Finset.mul_sum, band, missing]
          rw [hcost]
          dsimp only [bound, pressure]
          have hpow : Real.exp (4 * (exponent : ℕ)) = (Real.exp 4)^exponent := by
            rw [mul_comm, Real.exp_nat_mul]
          have hexp : Real.exp (3*η*pairs) = Real.exp (η*pairs) * Real.exp (2*η*pairs) := by
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hpow, mul_pow, hexp]
          ring)
  have hcoeff (v : Fin (k+1)) (tag : Bool) : 0 ≤ coeff v tag := by
    unfold coeff
    cases h.1 v <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  have hcost (v : Fin (k+1)) (tag : Bool) : 0 ≤ cost v tag := by
    dsimp only [cost]
    positivity
  have hw : cut.cutoff.weights = w := by rw [hcut]; rfl
  have hAmp (v : Fin (k+1)) : ‖amp v‖ ≤ ∑ tag, coeff v tag := by
    simpa only [amp, coeff, hw] using physicalT3_uvAmplitude_zero_norm_le_split Q hT cut G.twist (h.1 v)
  have hmass' : (∏ v, ‖amp v‖) * residual ≤
      (decay * pressure) * ∏ v, ∑ tag, coeff v tag / det v tag * cost v tag :=
    (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => hAmp v))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)).trans
        (prod_mul_residual_le_of_patchPrices coeff det cost (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (Real.exp_nonneg _) hpressure) hcoeff (fun _ _ => norm_nonneg _) hcost hdet hpatch)
  have hf : ‖f.wickSign‖ = 1 := by
    obtain ⟨s, hs⟩ := f.wickSign_is_unit_sign
    rw [hs]
    exact firstTree_unitSign_norm _
  have hsign : ‖(contractionHistorySign hist : ℂ)‖ = 1 := firstTree_unitSign_norm _
  have hrow : (∑ j ∈ B, ‖row j‖) =
      (((k+1).factorial : ℝ)⁻¹ * ‖contractionCovarianceProduct (P.submatrix l m) hist‖) *
        ((∏ v, ‖amp v‖) * residual) := by
    simp only [row, outerBBFFirstChange, sign, norm_mul, norm_inv, Complex.norm_natCast,
      hf, hsign, mul_one, norm_prod, ← Finset.mul_sum, residual]
    ac_rfl
  rw [hrow]
  exact (mul_le_mul_of_nonneg_left hmass' (by positivity)).trans_eq (by dsimp only [decay, pressure]; ac_rfl)

end TiltedIsing.Impl.RG.Packet3

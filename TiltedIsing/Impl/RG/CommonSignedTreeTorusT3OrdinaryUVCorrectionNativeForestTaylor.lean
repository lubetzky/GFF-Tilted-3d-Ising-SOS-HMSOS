-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionForestTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedSampledLinks
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedNativeImageRows
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedReceivingTaylor
import Mathlib.Tactic

/-! # The joint compensator coefficient of an original native image row -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

private theorem taggedDenominator_analytic {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (u : Fin G.modes) :
    AnalyticAt ℂ (fun z => (uvTaggedImageDenominator G S O z u)⁻¹) 0 := by
  unfold uvTaggedImageDenominator
  exact (analyticAt_const.fun_add (analyticAt_const.fun_mul
    (analyticAt_id.fun_mul analyticAt_const))).inv (by simp)

private theorem taggedReceiving_analytic {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (c : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    AnalyticAt ℂ (fun z => uvTaggedReceivingCoefficient G S O z c q α x) 0 := by
  let L := (assignedSiteLinear G α x).comp
    (G.projection (physicalNativeShellChart (movingNativeChart O)) 0)
  let v := physicalT3OuterProjectedSite G O c q
  rw [show (fun z => uvTaggedReceivingCoefficient G S O z c q α x) =
      fun z => ∑ j : Fin (2*G.modes),
        L (Pi.single j 1) * v j * (uvTaggedImageDenominator G S O z (receivingMode j))⁻¹ from
    funext fun z => by
      unfold uvTaggedReceivingCoefficient
      simpa only [L, LinearMap.comp_apply, assignedSiteLinear_apply, v] using
        diagonalScaling_readout (fun u => (uvTaggedImageDenominator G S O z u)⁻¹) L v]
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.fun_mul (taggedDenominator_analytic G S O (receivingMode j))

private theorem taggedSiteCovariance_analytic {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i j : Fin (Fintype.card X[T])) :
    AnalyticAt ℂ (fun z => uvTaggedSiteCovariance G S O cut r out z i j) 0 := by
  simp only [uvTaggedSiteCovariance, Matrix.add_apply, Matrix.of_apply]
  apply analyticAt_const.fun_add
  apply Finset.analyticAt_fun_sum
  intro u _
  apply Finset.analyticAt_fun_sum
  intro v _
  by_cases huv : u = v
  · subst v
    simp only [Matrix.diagonal_apply_eq, div_eq_mul_inv]
    exact (analyticAt_const.fun_mul
      (analyticAt_const.fun_mul (taggedDenominator_analytic G S O u))).fun_mul analyticAt_const
  · simp only [Matrix.diagonal_apply_ne _ huv, mul_zero, zero_mul]
    exact analyticAt_const

/-- The finite jet of a scalar series, indexed by compensator order. -/
@[expose] noncomputable def uvCompensatorJet (n : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ k : Fin (n + 1), Polynomial.monomial k.val (c k.val)

/-- The jet retains each prescribed coefficient through its cutoff. -/
theorem uvCompensatorJet_coeff (n : ℕ) (c : ℕ → ℂ) {k : ℕ} (hk : k ≤ n) :
    (uvCompensatorJet n c).coeff k = c k := by
  unfold uvCompensatorJet
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1))]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_monomial, ite_eq_right (fun he => hl (Fin.ext he))]
  · simp

/-- The completed order of the sampled cutoff-zero reciprocal. -/
@[expose] noncomputable def uvTaggedLinkPower {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (n : ℕ) (u : Fin G.modes) : ℂ :=
  ∑' path : Fin n → Pt, ∏ a, uvTaggedPlaneLink G S O u (path a)

/-- The finite covariance jet at an original pair of fast site indices.
The receiving section is completed by summing the ordered relative links. -/
@[expose] noncomputable def uvTaggedNativeCovarianceJet {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (n : ℕ) (i j : Fin (Fintype.card X[T])) : Polynomial ℂ :=
  let c := physicalTorusUVIntegratedDiagonal G O 0
  let f := ((firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid (movingNativeChart O).shell.p)).comp
    (physicalTorusUVSiteLift cut G.twist r out)
  let colour := torusFirstStepGeneratorColorEquiv G.modes
  let b := (colour (f (blackVector i))).1
  let w := (colour (f (whiteVector j))).2
  uvCompensatorJet n fun k =>
    (if k = 0 then witnessMovingPhysicalSiteCovariance T S.family S.member G.twist i j else 0) +
      ∑ u, b u * c u * w u * uvTaggedLinkPower G S O k u

/-- The finite jet of the actual ordered receiving coefficient at a site.
Both physical mode masks act on the same sampled relative link powers. -/
@[expose] noncomputable def uvTaggedNativeReceivingJet {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (n : ℕ) (c : Fin 2) (q : X[T])
    (α : Fin 4) (x : Q[T]) : Polynomial ℂ :=
  let P := G.projection (physicalNativeShellChart (movingNativeChart O)) 0
  let v := physicalT3OuterProjectedSite G O c q
  uvCompensatorJet n fun k => physicalT3AssignedSiteReadout G
    (P (physicalTorusFieldDiagonalScaling (fun u => uvTaggedLinkPower G S O k u) v)) α x

private theorem factorial_mul_normalized {k : ℕ} {a b : ℂ}
    (h : (k.factorial : ℂ)⁻¹ * a = b) : a = (k.factorial : ℂ) * b := by
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero), one_mul]

private theorem covarianceJet_agrees {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (n : ℕ) (i j : Fin (Fintype.card X[T])) :
    AnalyticAt ℂ (fun z => uvTaggedSiteCovariance G S O cut r out z i j) 0 ∧
      ∀ k ≤ n, iteratedDeriv k (fun z => uvTaggedSiteCovariance G S O cut r out z i j) 0 =
        (k.factorial : ℂ) * (uvTaggedNativeCovarianceJet G S O cut r out n i j).coeff k := by
  refine ⟨taggedSiteCovariance_analytic G S O cut r out i j, fun k hk => ?_⟩
  apply factorial_mul_normalized
  simpa only [uvTaggedNativeCovarianceJet, uvCompensatorJet_coeff _ _ hk, uvTaggedLinkPower] using
    uvTaggedSiteCovariance_iteratedDeriv_eq_planeLinks_of_memberReserves G S O hO hM cut r out i j k

private theorem receivingJet_agrees {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (n : ℕ) (c : Fin 2) (q : X[T]) (α : Fin 4) (x : Q[T]) :
    AnalyticAt ℂ (fun z => uvTaggedReceivingCoefficient G S O z c q α x) 0 ∧
      ∀ k ≤ n, iteratedDeriv k (fun z => uvTaggedReceivingCoefficient G S O z c q α x) 0 =
        (k.factorial : ℂ) * (uvTaggedNativeReceivingJet G S O n c q α x).coeff k := by
  refine ⟨taggedReceiving_analytic G S O c q α x, fun k hk => ?_⟩
  apply factorial_mul_normalized
  simpa only [uvTaggedNativeReceivingJet, uvCompensatorJet_coeff _ _ hk, uvTaggedLinkPower] using
    uvTaggedReceivingCoefficient_iteratedDeriv_eq_planeLinks_of_memberReserves G S O hO hM c q α x k

private theorem scale_forestJet (a : ℂ) {f : ℂ → ℂ} {P : Polynomial ℂ} {n : ℕ}
    (h : AnalyticAt ℂ f 0 ∧
      ∀ m ≤ n, iteratedDeriv m f 0 = (m.factorial : ℂ) * P.coeff m) :
    AnalyticAt ℂ (fun z => a * f z) 0 ∧
      ∀ m ≤ n, iteratedDeriv m (fun z => a * f z) 0 =
        (m.factorial : ℂ) * (Polynomial.C a * P).coeff m := by
  refine ⟨analyticAt_const.fun_mul h.1, fun m hm => ?_⟩
  rw [iteratedDeriv_const_mul_field, h.2 m hm, Polynomial.coeff_C_mul, mul_left_comm]

/-- The single compensator jet of an original native image row. Its
covariance and receiving entries use the signed sampled link powers. -/
@[expose] noncomputable def UVQuotientCutoff.taggedNativeImageRowJet
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (n : ℕ) : Polynomial ℂ :=
    let p := uvEmittingLabel h.val
    let l i := v.2 (Fin.cast h.property.2.2 i)
    let word := physicalTorusOuterWords h.val.1
    let label := firstTreeInputSlotLabel word
    let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
    let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
      (firstTreeBalancedRoleEnum role h.val.2.1.property)
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
    let forest := h.val.2.2.1.val
    let history := h.val.2.2.2.1.val
    let factor := ((k.val + 1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ)
    let endpoint (j : Fin (k.val + 1)) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
      (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)) (h.val.1 j)
    let image := ∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
      (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (a i).1).1) (a i).2.val
    let C := fun i j => uvTaggedNativeCovarianceJet G S O cut r out n (b i) (w j)
    let R := fun i => uvTaggedNativeReceivingJet G S O n (p i).2 (out (a i).1).1 (l i).1.1 (l i).2
    Polynomial.C ((v.1.factorial : ℂ) * image) *
      uvTestedForestPolynomial forest f.blackVertex f.whiteVertex history factor endpoint C R

/-- One native image address at any compensator order. The connected
factorial, Wick sign, deletion history, image lines and ordered receivers
are unchanged. The polynomial coefficient shares the order across all
contractions and all emitted slots of that address. -/
theorem UVQuotientCutoff.taggedNativeImageRow_taylor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (o : X[T] → HexCoord) {images : Fin (2*d) → Finset Γ[T]}
    {E : Finset CoefficientRgEdge} (F : UVQuotientCutoff T E)
    (v : QuotientWord T) (k : ↥F.orders) (h : UVNativeWordHistory F k v.1)
    (a : Fin (physicalT3OuterEmittedDegree h.val) → UVOutgoingImageAddress images) (n : ℕ) :
    let row := F.taggedNativeImageRow D β ξ hT G S O cut r out o v k h a
    let jet := F.taggedNativeImageRowJet D β ξ hT G S O cut r out o v k h a n
    AnalyticAt ℂ row 0 ∧ ∀ m ≤ n, iteratedDeriv m row 0 = (m.factorial : ℂ) * jet.coeff m := by
  intro row jet
  let p := uvEmittingLabel h.val
  let l i := v.2 (Fin.cast h.property.2.2 i)
  let word := physicalTorusOuterWords h.val.1
  let label := firstTreeInputSlotLabel word
  let role := firstTreeChoiceRole (fun j => (label j).2 != 0) h.val.2.1.val
  let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
    (firstTreeBalancedRoleEnum role h.val.2.1.property)
  let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.val.2.1.property
  let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.val.2.1.property
  let forest := h.val.2.2.1.val
  let history := h.val.2.2.2.1.val
  let factor := ((k.val + 1).factorial : ℂ)⁻¹ * f.wickSign * (contractionHistorySign history : ℂ)
  let endpoint (j : Fin (k.val + 1)) := physicalTorusOuterAmplitude D β ξ hT cut G.twist
    (torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E)) (h.val.1 j)
  let image := ∏ i, physicalT3OuterSiteLine cut G.twist r (p i).2
    (o (rgBerezinCoordinateIndex T (p i).1)) (o (out (a i).1).1) (a i).2.val
  let C := fun i j => uvTaggedNativeCovarianceJet G S O cut r out n (b i) (w j)
  let R := fun i => uvTaggedNativeReceivingJet G S O n (p i).2 (out (a i).1).1 (l i).1.1 (l i).2
  let cov (z : ℂ) := (uvTaggedSiteCovariance G S O cut r out z).submatrix b w
  let recv (z : ℂ) i :=
    uvTaggedReceivingCoefficient G S O z (p i).2 (out (a i).1).1 (l i).1.1 (l i).2
  have ht := uvTestedForest_taylor forest f.blackVertex f.whiteVertex history
    h.val.2.2.1.property factor endpoint cov recv C R n
    (fun i j => covarianceJet_agrees G S O hO hM cut r out n (b i) (w j))
    (fun i => receivingJet_agrees G S O hO hM n (p i).2 (out (a i).1).1 (l i).1.1 (l i).2)
  have hrow :
      F.taggedNativeImageRow D β ξ hT G S O cut r out o v k h a =
        fun z => ((v.1.factorial : ℂ) * image) *
          (outerBBFProduct forest f.blackVertex f.whiteVertex history factor endpoint (cov z) *
            ∏ i, recv z i) := by
    funext z
    unfold UVQuotientCutoff.taggedNativeImageRow physicalT3OuterAllocatedBBFFactor
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
      sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil, sourceDirectionalDerivative, image, cov, recv, p, l, word, label, role,
      f, b, w, forest, history, factor, endpoint]
    ac_rfl
  let nativeBBF z := outerBBFProduct forest f.blackVertex f.whiteVertex history factor endpoint (cov z) *
    ∏ i, recv z i
  let nativeJet := uvTestedForestPolynomial forest f.blackVertex f.whiteVertex history factor endpoint C R
  let prefactor := (v.1.factorial : ℂ) * image
  have he : row = fun z => prefactor * nativeBBF z := hrow
  have hj : jet = Polynomial.C prefactor * nativeJet := rfl
  have ht' : AnalyticAt ℂ (fun z => prefactor * nativeBBF z) 0 ∧
      ∀ m ≤ n, iteratedDeriv m (fun z => prefactor * nativeBBF z) 0 =
        (m.factorial : ℂ) * (Polynomial.C prefactor * nativeJet).coeff m :=
    scale_forestJet prefactor ht
  exact he.symm ▸ hj.symm ▸ ht'

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

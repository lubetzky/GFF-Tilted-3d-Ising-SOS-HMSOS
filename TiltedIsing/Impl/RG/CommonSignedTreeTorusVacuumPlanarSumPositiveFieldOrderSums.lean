-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldPlanarOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitTerms
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldTorusPartition
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitCutoffAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterAllocations
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldTorusPartition
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeOrder
import Mathlib.Tactic

/-! # Signed physical torus field orders for positive source words -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

private theorem positiveSourceReadout_finset_sum
    {I : Type*} {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E)
    (A : Finset I) (row : I → CoefficientRgFiniteSource E → ℂ)
    (h : ∀ i ∈ A, AnalyticAt ℂ (row i) 0) :
    coefficientRgSourceTaylorReadout (fun X => ∑ i ∈ A, row i X) edges =
      ∑ i ∈ A, coefficientRgSourceTaylorReadout (row i) edges := by
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_fun_sum_apply (fun i hi => (h i hi).contDiffAt)]
  simp only [sum_apply, Finset.mul_sum]

/-- Read a positive source coefficient of one original outer history
by assigning its labelled directions to the original endpoints.
Multiple directions may hit one endpoint. The source factorial is outside
the allocation sum and the factor 1/k! is outside the connected tuple.
See the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterHistoryRow_positiveSource_eq_allocations
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} {n : ℕ} {J : Finset (RGTorusEdgeOrbit T)} {k m : ℕ}
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (L : GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace m)
    (U : Finset (Fin (2*m))) (i : PhysicalTorusOuterHistory J k m) (edges : Fin (n+1) → E) :
    let word := physicalTorusOuterWords i.1
    let label := firstTreeInputSlotLabel word
    let contraction := torusFirstStepBBFCoordinateEntry C (firstTreeInputWordFamily word)
      (fun j => (label j).2 != 0) (Prod.fst ∘ label) (Prod.fst ∘ label)
      (L ∘ physicalTorusOuterWordVector ∘ label) U i.2
    let endpoint v (A : CoefficientRgFiniteSource E) := physicalTorusOuterAmplitude D β ξ hT cut y
      (torusFirstStepProjectSources T E A) (i.1 v)
    let direction : Fin (n+1) → CoefficientRgFiniteSource E := fun i => Pi.single (edges i) 1
    coefficientRgSourceTaylorReadout (fun A => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E A) C L U i) edges =
      ((n+1).factorial : ℂ)⁻¹ * (k.factorial : ℂ)⁻¹ * contraction *
        ∑ owner : Fin (n+1) → Fin k, ∏ v,
          sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (endpoint v) 0 := by
  intro word label contraction endpoint direction
  let f (A : CoefficientRgFiniteSource E) := ∏ v, endpoint v A
  have hf : AnalyticAt ℂ f 0 := Finset.univ.analyticAt_fun_prod (fun v _ =>
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) 0)
  have hrow :
      (fun A => physicalTorusOuterHistoryRow D β ξ hT cut y
        (torusFirstStepProjectSources T E A) C L U i) =
        fun A => ((k.factorial : ℂ)⁻¹ * contraction) • f A := by
    funext A
    change ((k.factorial : ℂ)⁻¹ * f A) * contraction = _
    rw [smul_eq_mul]
    ring
  unfold coefficientRgSourceTaylorReadout
  rw [hrow, iteratedFDeriv_const_smul_apply' hf.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  change _ * (_ * iteratedFDeriv ℂ (n+1) (fun A => ∏ v, endpoint v A) 0 direction) = _
  rw [iteratedFDeriv_prod_eq_sourceAllocations endpoint (fun v =>
    outerSourceAmplitude_analyticAt D β ξ hT cut y E (i.1 v) 0)]
  ring

/-- Take the positive source coefficient of a native field order
before lifting its histories. Multiple directions may hit one endpoint. -/
theorem physicalTorusUVSiteFieldLogOrder_positiveSource_hasSum_history
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E)
    (j : Fin 2) (k : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let row (i : PhysicalTorusOuterHistory J (k+1) G.modes) (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterHistoryRow F β ξ hT cut G.twist (torusFirstStepProjectSources T E X) C L U i
    HasSum (fun i => coefficientRgSourceTaylorReadout (row i) edges)
      (coefficientRgSourceTaylorReadout (fun X =>
        (monomialBasis G.modes).coord U
          (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) edges) := by
  intro J C L row
  let I := PhysicalTorusOuterHistory J (k+1) G.modes
  letI finiteHistories : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  have he : (fun X => (monomialBasis G.modes).coord U
      (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) =
      (fun X => ∑ i : I, row i X) := by
    funext X
    exact (HasSum.tsum_eq
      (physicalTorusUVSiteFieldLogOrder_coord_hasSum_history F β ξ hT G S O cut r out X j k U)).symm.trans
        (tsum_fintype (f := fun i : I => row i X))
  rw [he,positiveSourceReadout_finset_sum edges Finset.univ row]
  · exact hasSum_fintype _
  · intro i _
    exact physicalTorusOuterHistoryRow_analyticAt F β ξ hT cut G.twist C L U i 0

/-- At one connected order the complete allocated sum is the positive-source
physical field coefficient on the original absorbed site carrier. -/
theorem physicalTorusUVSiteFieldLogOrder_positiveSource_hasSum_allocated
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E)
    (j : Fin 2) (k : ℕ) (U : Finset (Fin (2*G.modes))) :
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r out j
    let L := physicalTorusUVRetainedSiteMap G S O cut r out j
    let I := PhysicalTorusOuterHistory J (k+1) G.modes
    let word := edges
    HasSum (fun i : I × (Fin (n+1) → Fin (k+1)) =>
        physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C word L U i.1 i.2)
      (coefficientRgSourceTaylorReadout (fun X =>
        (monomialBasis G.modes).coord U
          (physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r out X j (k+1))) word) := by
  intro J C L I word
  let _ : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  let A (i : I) (owner : Fin (n+1) → Fin (k+1)) :=
    physicalTorusFieldAllocatedCutoffRow F β ξ hT cut G.twist C word L U i owner
  have hrow (i : I) :
      coefficientRgSourceTaylorReadout
        (fun X => physicalTorusOuterHistoryRow F β ξ hT cut G.twist
          (torusFirstStepProjectSources T E X) C L U i) word =
      ∑ owner, A i owner := by
    rw [physicalTorusOuterHistoryRow_positiveSource_eq_allocations, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold A physicalTorusFieldAllocatedCutoffRow
    dsimp only [word]
    ring
  have hs := physicalTorusUVSiteFieldLogOrder_positiveSource_hasSum_history F β ξ hT G S O cut r out edges j k U
  rw [← hs.tsum_eq, tsum_fintype]
  change HasSum (fun p : I × (Fin (n+1) → Fin (k+1)) => A p.1 p.2)
    (∑ i : I, coefficientRgSourceTaylorReadout
      (fun X => physicalTorusOuterHistoryRow F β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) C L U i) word)
  simp_rw [hrow]
  rw [← Fintype.sum_prod_type (fun p : I × (Fin (n+1) → Fin (k+1)) => A p.1 p.2)]
  exact hasSum_fintype _

/-- The actual positive-source field order is the sum of the regular native
torus rows and the exceptional torus rows, marked at their earliest
large endpoint. All endpoint, output and source labels are those of
the original field moment. -/
theorem physicalTorusUVSiteFieldLogOrder_positiveSource_eq_regular_add_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E) (j : Fin 2) (k : ℕ)
    (U : Finset (Fin (2*G.modes))) :
    let word := edges
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
    let reg := physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r (k := k) (word := word) j U
    let exc (a : PhysicalFieldExceptionalHistory D T word k G.modes) :=
      physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist C word L U a.1 a.2.1.val
    coefficientRgSourceTaylorReadout (fun X =>
      (monomialBasis G.modes).coord U
        (physicalTorusUVSiteFieldLogOrder D β ξ hT G S O cut r G.sites X j (k+1))) word =
      (∑' a, reg a) + (∑' a, exc a) := by
  intro word C L reg exc
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let I := PhysicalTorusOuterHistory J (k+1) G.modes × (Fin (n+1) → Fin (k+1))
  let A := PhysicalFieldRegularAllocatedHistory D T word k G.modes
  let B := PhysicalFieldExceptionalHistory D T word k G.modes
  let incident : Set I := {z | VacuumTorusAllocationIncident word z.2 z.1.1}
  let row (z : I) := physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist C word L U z.1 z.2
  let _ : Fintype I := by unfold I PhysicalTorusOuterHistory; infer_instance
  let _ : Finite (A ⊕ B) := Finite.of_injective (fieldTorusPartitionEquiv D T word k G.modes)
    (fieldTorusPartitionEquiv D T word k G.modes).injective
  let _ : Finite A := Finite.of_injective (Sum.inl : A → A ⊕ B) Sum.inl_injective
  let _ : Finite B := Finite.of_injective (Sum.inr : B → A ⊕ B) Sum.inr_injective
  have hrow := physicalTorusUVSiteFieldLogOrder_positiveSource_hasSum_allocated D β ξ hT G S O cut r G.sites edges j k U
  have hsupport : Function.support row ⊆ incident := by
    intro z hz
    by_contra hn
    exact hz (physicalTorusFieldAllocatedCutoffRow_eq_zero_of_not_incident
      D β ξ hT cut G.twist C word L U z.1 z.2 hn)
  calc
    _ = ∑' z : I, row z := hrow.tsum_eq.symm
    _ = ∑' z : incident, row z.val := (tsum_subtype_eq_of_support_subset hsupport).symm
    _ = ∑' a : A ⊕ B, Sum.elim reg exc a := by
      let F : A ⊕ B ≃ incident := fieldTorusPartitionEquiv D T word k G.modes
      exact (F.tsum_eq (fun z => row z.val)).symm.trans (tsum_congr fun a => by cases a <;> rfl)
    _ = _ := Summable.tsum_sum (f := Sum.elim reg exc) Summable.of_finite Summable.of_finite

/-- With absolute planar mass on the regular fibres and the omitted
histories, the named field rows sum to the positive-source physical field
order minus the regular and omitted planar orders. The two long
branches each keep their native contraction. -/
theorem physicalFieldSplit_hasSum_positiveSourceOrder_of_planarMass_and_periodization
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ)
    (j : Fin 2) (U : Finset (Fin (2*G.modes)))
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O j p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O j p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j i k))
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E) (k : ℕ) :
    let word := edges
    let A := PhysicalFieldRegularAllocatedHistory D T word k G.modes
    let P (a : A) := physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r j U a
    let B := Σ owner : Fin (n+1) → Fin (k+1), PhysicalFieldOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner G.modes
    let om (b : B) := physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O (Subtype.val ∘ word)
      b.1 b.2.1 b.2.2.1 j U
    let row := physicalFieldSplitRow D β ξ hT G cut S O r (k := k) word j U
    (∀ a : A, Summable (fun u => ‖P a u‖)) →
    Summable (fun b : B => ‖om b‖) →
    Summable (fun c => ‖row c‖) ∧ HasSum row
      (coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord U
          (physicalTorusUVSiteFieldLogOrder D β ξ hT G S O cut r G.sites X j (k+1))) word -
        ((∑' i : Σ a : A, a.Lifts hT, P i.1 i.2) + ∑' b : B, om b)) := by
  intro word A P B om row hp hom
  let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
  let D' := PhysicalFieldExceptionalHistory D T word k G.modes
  let exc (a : D') :=
    physicalTorusFieldAllocatedCutoffRow D β ξ hT cut G.twist C word L U a.1 a.2.1.val
  let torus (a : A) := physicalFieldRegularTorusTreeRow D β ξ hT G cut S O r j U a
  let reg (a : A) := physicalFieldRegularSplitRow D β ξ hT G cut S O r j U a
  let _ : Finite A := by unfold A PhysicalFieldRegularAllocatedHistory; infer_instance
  let _ : Finite D' := by unfold D' PhysicalFieldExceptionalHistory PhysicalTorusOuterHistory; infer_instance
  have ha (a : A) := physicalFieldRegularSplit_hasSum_of_planarMass_and_periodization
    D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r j U himage a (hp a)
  have hreg := tsum_finite_sigma_of_norm reg (fun a => (ha a).1)
  have hplane := tsum_finite_sigma_of_norm P hp
  have hex : Summable (fun a => ‖exc a‖) := Summable.of_finite
  have hneg : Summable (fun b => ‖-om b‖) := by simpa only [norm_neg] using hom
  have hrow : Summable (fun c => ‖row c‖) := Summable.sum _ hreg.1 (Summable.sum _ hex hneg)
  refine ⟨hrow, hrow.of_norm.hasSum_iff.mpr ?_⟩
  rw [Summable.tsum_sum (f := row) hreg.1.of_norm (Summable.sum _ hex.of_norm hneg.of_norm)]
  have he : (fun z : D' ⊕ B => row (.inr z)) = Sum.elim exc (fun b => -om b) := by
    funext z
    cases z <;> rfl
  rw [he]
  change (∑' i : Σ a, a.SplitIndex hT, reg i.1 i.2) +
    (∑' z : D' ⊕ B, Sum.elim exc (fun b => -om b) z) = _
  rw [Summable.tsum_sum (f := Sum.elim exc (fun b => -om b)) hex.of_norm hneg.of_norm]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [tsum_neg, hreg.2, hplane.2,
    physicalTorusUVSiteFieldLogOrder_positiveSource_eq_regular_add_exceptional D β ξ hT G S O cut r edges j k U]
  have hsum : (∑' a, ∑' c, reg a c) = (∑' a, torus a) - ∑' a, ∑' u, P a u := by
    rw [← Summable.tsum_sub (f := torus) (g := fun a : A => ∑' u, P a u)
      Summable.of_finite Summable.of_finite]
    exact tsum_congr (fun a => (ha a).2.tsum_eq)
  change _ = (∑' a, torus a) + (∑' a, exc a) - ((∑' a, ∑' u, P a u) + ∑' b, om b)
  rw [hsum]
  abel

/-- Lift the exact comparison at every connected order to the full
signed row sum. The two input sums are on their original carriers.
Both absolute hypotheses concern the actual contraction coefficients. -/
theorem physicalFieldSplit_positiveSource_hasSum_of_originalOrderSums
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (himage : ∀ (p q : HexCoord) (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))),
      (p : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (q : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      Summable (fun γ => ‖physicalVacuumNativeSiteImage S O 1 p q γ‖) ∧
      HasSum (physicalVacuumNativeSiteImage S O 1 p q)
        (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 1 i k))
    {E : Finset CoefficientRgEdge} {n : ℕ} (edges : Fin (n+1) → E) (U : Finset (Fin (2*G.modes))) (u b : ℂ) :
    let word := edges
    let bare (k : ℕ)
        (z : Σ owner : Fin (n+1) → Fin (k+1), Σ p : VacuumPlanarTuple T (Subtype.val ∘ word) owner,
          PhysicalFieldBarePlanarHistory p.val.1 G.modes) :=
      physicalFieldBarePlanarCutoffRow D β ξ cut.cutoff.weights G S O (Subtype.val ∘ word)
        z.1 z.2.1 z.2.2 1 U
    let read k := coefficientRgSourceTaylorReadout (fun X => (monomialBasis G.modes).coord U
      (physicalTorusUVSiteFieldLogOrder D β ξ hT G S O cut r G.sites X 1 (k+1))) word
    let coeff (i : Σ k, PhysicalFieldSplitIndex D hT word k G.modes) :=
      physicalFieldSplitRow D β ξ hT G cut S O r word 1 U i.2
    (∀ k, Summable (fun z => ‖bare k z‖)) →
    (∀ k (a : PhysicalFieldRegularAllocatedHistory D T word k G.modes),
      Summable (fun q => ‖physicalFieldRegularPlaneTreeRow D β ξ hT G cut S O r 1 U a q‖)) →
    (∀ k, Summable (fun z : Σ owner : Fin (n+1) → Fin (k+1),
        PhysicalFieldOmittedPlanarHistory D (T := T) (Subtype.val ∘ word) owner G.modes =>
      ‖bare k ⟨z.1,z.2.1,z.2.2.1⟩‖)) →
    HasSum read u → HasSum (fun k => ∑' z, bare k z) b →
    Summable (fun i => ‖coeff i‖) →
    HasSum coeff (u-b) := by
  intro word bare read coeff hBare hRegular hOmitted hTorus hPlane hCoeff
  have hOrder (k : ℕ) :
      HasSum (fun z => coeff ⟨k,z⟩) (read k - (∑' z, bare k z)) := by
    have h := (physicalFieldSplit_hasSum_positiveSourceOrder_of_planarMass_and_periodization
      D β hβ ξ hξ hT G cut hy₀ hy₁ hy₂ S O r 1 U himage edges k (hRegular k) (hOmitted k)).2
    have hp := physicalFieldPlaneOrder_eq_original_of_mass_and_plateau
      D β ξ hT G cut S O r hr 1 hsep hslow (k := k) word U (hRegular k) (hOmitted k) (hBare k)
    rwa [hp] at h
  apply hCoeff.of_norm.hasSum_iff.mpr
  rw [hCoeff.of_norm.tsum_sigma, ← (hTorus.sub hPlane).tsum_eq]
  exact tsum_congr fun k => (hOrder k).tsum_eq

end TiltedIsing.Impl.RG.Packet3

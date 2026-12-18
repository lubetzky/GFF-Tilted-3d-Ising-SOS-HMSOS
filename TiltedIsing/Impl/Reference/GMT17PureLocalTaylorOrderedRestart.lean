-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedStepBound
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedLocal
public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetLog
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEvenLog
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageInvariant
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSectorTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedJets
import Mathlib.Tactic

/-! # Spatially ordered representatives of the actual reference step

On the retained modes the finite shell logarithm has the same exact
restart and uniform bound with the spatially ordered Taylor patches.
This gives representatives for fixed-order limits on refining grids.
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- Apply the exact local form to the actual finite connected logarithm.
The input symmetries pass through the shell integral and the scalar
subtraction. -/
theorem pureLocalPotential_succ_eq_averagedOrderedLocal_of_summable
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    (t : ℝ) (J : ℕ) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (hgrid : ∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Y : Algebra (taylorJetDim N))
    (hrep : restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (htrans : ∀ a : Fin N × Fin N, taylorJetTranslate a Y = Y)
    (hchiral : ∀ u, siteScaleBy (taylorJetChiralWeight u) Y = Y)
    (hSum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    let Z := siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.pureLocalStepCovariance c0 t J L)) Y
    let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
    let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
    let I := taylorJetGridAverage N (taylorTrimLinearOrdered c0 L J taylorTrimLegLexRank false U)
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
      ∃ r : LocalValues,
        projectPureLocalModes (lowShellModes c0 L (J + 1)) (P.pureLocalPotential c0 t (J + 1) L) =
          projectPureLocalModes (lowShellModes c0 L (J + 1))
            (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) := by
  let g := P.pureLocalStepCovariance c0 t J L
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true) g
  let Z := siteLogSum C Y
  let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
  let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) z
  obtain ⟨hvac, hpot⟩ :=
    P.pureLocalPotential_succ_project_eq_site_of_summable c0 hc t J L N hV Y hrep hSum
  refine ⟨hvac, ?_⟩
  have htransU (a : Fin N × Fin N) : taylorJetTranslate a U = U := by
    have h := taylorJetLogSum_translate_of_summable c0 L hN a g Y hSum
    rw [htrans a] at h
    change Z = taylorJetTranslate a Z at h
    simp only [U, map_sub, AlgHom.commutes, ← h]
  have hchiralU (u : ℤˣ → ℂˣ) : siteScaleBy (taylorJetChiralWeight u) U = U := by
    have h := P.taylorJetLogSum_chiral_of_summable c0 hL.ne' hN J
      (P.pureLocalScalarRatio c0 t J) u Y hSum
    rw [hchiral u] at h
    change Z = siteScaleBy (taylorJetChiralWeight u) Z at h
    simp only [U, map_sub, AlgHom.commutes, ← h]
  have hs : (monomialBasis (taylorJetDim N)).coord ∅ U = 0 := by
    simp only [U, map_sub, ← algebraMapInv_eq_coord_empty, AlgHom.commutes]
    rw [algebraMapInv_eq_coord_empty]
    exact sub_self z
  obtain ⟨r, hr⟩ := retainedTaylorJetReadout_eq_orderedRemainder_add_local_of_invariant
    c0 L taylorTrimLegLexRank hc hL hN J hgrid U (taylorJetGridAverage_eq_of_invariant hN U htransU) hchiralU hs
  refine ⟨r, ?_⟩
  have hh := congrArg (projectPureLocalModes (lowShellModes c0 L (J + 1))) hpot
  simp only [projectPureLocalModes_projectPureLocalModes_of_subset
    (lowShellModes_succ_subset c0 hc L J)] at hh
  rw [hh]
  exact hr

/-- A projected Taylor representative satisfying the activity and
symmetry bounds yields a projected representative at the next scale.
The constants of the irrelevant estimate are independent of both
scales and volume. The finite local correction is charged to the
quadratic tail with its own activity budget. The irrelevant output is
the explicit averaged ordered trim of the convergent shell series.
When the corners are present the local branch is their anchored readout. -/
theorem pureLocalPotential_succ_orderedTaylorSplit_with_anchoredReadout_of_restartBounds
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
          ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
          L ≤ N * (Real.pi / c0) →
          (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) →
          ∀ (t : ℝ) (I : Algebra (taylorJetDim N)) (r : LocalValues),
          scalarPart (P.pureLocalPotential c0 t k L) = 0 →
          projectPureLocalModes (lowShellModes c0 L k) (P.pureLocalPotential c0 t k L) =
            projectPureLocalModes (lowShellModes c0 L k)
              (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) →
          let s := limitLocalValues c0 (P.pureLocalPotential c0 t k)
          let z := P.pureLocalScalarRatio c0 t k
          let V := siteRescaleEven (1+z)⁻¹ I
          let W := siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N (localValuesDifference r s))
          let Q := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
          let Y := (V+W) + Q
          ‖z‖ ≤ 1/2 →
          (∀ a, taylorJetTranslate a I = I) →
          (∀ u, siteScaleBy (taylorJetChiralWeight u) I = I) →
          (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          ∀ δ e : ℝ, 0 ≤ δ → 0 ≤ e → δ + |t| * ρ^4 + e ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let I' := taylorJetGridAverage N
            (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y))
          scalarPart (P.pureLocalStepArgument c0 t k L) ≠ 0 ∧
          scalarPart (P.pureLocalPotential c0 t (k+1) L) = 0 ∧
          (∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
            (siteLogCoefficient C Y n)‖) ∧
          let Z := siteLogSum C Y
          let U := Z - algebraMap ℂ (Algebra (taylorJetDim N))
            ((monomialBasis (taylorJetDim N)).coord ∅ Z)
          let loc := finiteLocalValues c0 L (taylorGridAverage c0 L N
            (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true U)))
          ∃ r' : LocalValues,
            (((0,0) : ℤ × ℤ) ∈ irModes c0 L → (-1,0) ∈ irModes c0 L →
              (0,-1) ∈ irModes c0 L → (-1,-1) ∈ irModes c0 L → r' = loc) ∧
            projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
              projectPureLocalModes (lowShellModes c0 L (k+1))
                (taylorJetReadout c0 L N I' + localValuesPolynomial c0 L r') ∧
            (∀ S, (monomialBasis (taylorJetDim N)).repr I' S ≠ 0 →
              Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
                ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
            (∀ a, taylorJetTranslate a I' = I') ∧
            (∀ u, siteScaleBy (taylorJetChiralWeight u) I' = I') ∧
            ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
              taylorJetDiameterPhysicalActivity L N (k+1) κ ρ (siteRescaleEven ζ⁻¹ I') g ≤
                ENNReal.ofReal ((q*δ + B*(δ + |t| * ρ^4 + e)^2)*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ := taylorJetDiameterPhysicalActivity_orderedRestart_le_of_small P c0 hc
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  refine ⟨ε,q,B,hε,hq,hq1,hB,?_⟩
  intro k L hsize N hN hm hgrid t I r hscalar hsplit s z V W Q Y hz hIt hIch hI δ e hδ he hsmall hVact hWact
  have hL : 0 < L := (by positivity : 0 < (2 : ℝ)^k).trans_le hsize
  let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
    (P.shellCovariance c0 L k z)
  let basis := monomialBasis (taylorJetDim N)
  have hV S (h : basis.repr V S ≠ 0) := hI S (by
    intro h0
    exact h (by simp only [basis, V, repr_siteRescaleEven, h0, mul_zero]))
  have hW S (h : basis.repr W S ≠ 0) : Even S.card ∧ 2 ≤ S.card := by
    have hn : basis.repr (taylorJetLocalPolynomial L N (localValuesDifference r s)) S ≠ 0 := by
      intro h0
      exact h (by simp only [basis, W, repr_siteRescaleEven, h0, mul_zero])
    rcases taylorJetLocalPolynomial_card_of_repr_ne_zero L N _ S hn with h2 | h4
    · rw [h2]; decide
    · rw [h4]; decide
  have heven S (h : basis.repr Y S ≠ 0) : Even S.card := by
    by_contra hn
    have hv : basis.repr V S = 0 := by by_contra hx; exact hn (hV S hx).1
    have hw : basis.repr W S = 0 := by by_contra hx; exact hn (hW S hx).1
    have hq : basis.repr (taylorJetQuartic N) S = 0 := by
      by_contra hx
      exact hn (by rw [taylorJetQuartic_card_of_repr_ne_zero N S hx]; decide)
    apply h
    simp only [Y,Q,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,hv,hw,hq,smul_zero,add_zero]
  obtain ⟨hWt,hWch⟩ := taylorJetLocalPolynomial_symmetries (N := N) L (localValuesDifference r s)
  have ht (a : Fin N × Fin N) : taylorJetTranslate a Y = Y := by
    have hc' (X : Algebra (taylorJetDim N)) :
        taylorJetTranslate a (siteRescaleEven (1+z)⁻¹ X) =
          siteRescaleEven (1+z)⁻¹ (taylorJetTranslate a X) := by
      unfold taylorJetTranslate
      rw [siteRescaleEven_map]
    simp only [Y,V,W,Q,map_add,map_smul,hc',hIt,hWt,taylorJetTranslate_taylorJetQuartic]
  have hch (u : ℤˣ → ℂˣ) : siteScaleBy (taylorJetChiralWeight u) Y = Y := by
    have hc' (X : Algebra (taylorJetDim N)) :
        siteScaleBy (taylorJetChiralWeight u) (siteRescaleEven (1+z)⁻¹ X) =
          siteRescaleEven (1+z)⁻¹ (siteScaleBy (taylorJetChiralWeight u) X) := by
      unfold siteScaleBy
      rw [siteRescaleEven_map]
    simp only [Y,V,W,Q,map_add,map_smul,hc',hIch,hWch,siteScaleBy_taylorJetChiralWeight_taylorJetQuartic]
  have htrimW : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogCoefficient C W 1) = 0 :=
    taylorTrimLinearOrdered_one_rescaled_localPolynomial_eq_zero taylorTrimLegLexRank P c0 hc hL hN k z (1+z)⁻¹
      (localValuesDifference r s)
  have hstep' (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96) :=
    hstep k hsize hN hm z hz ζ hζ t V W hV hW δ e hδ he hsmall hVact hWact htrimW
  have hsum := (hstep' 1 (by norm_num)).1
  have hrep := P.splitPureLocalStepInput_eq_taylor_of_projected_decomposition c0 t k hL hN hgrid I r hsplit
  have hy : Q + siteRescaleEven (1+z)⁻¹ (I + taylorJetLocalPolynomial L N (localValuesDifference r s)) = Y := by
    simp only [Y,V,W,map_add,add_comm Q]
  dsimp only at hrep
  rw [show P.scalarRatio s = z from rfl, hy] at hrep
  obtain ⟨hvac,r',hr'⟩ := P.pureLocalPotential_succ_eq_averagedOrderedLocal_of_summable c0 hc t k hL hN hgrid
    hscalar Y hrep ht hch hsum
  let Z := siteLogSum C Y
  let I' := taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false Z)
  have hZ : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false
      (Z - algebraMap ℂ (Algebra (taylorJetDim N)) (basis.coord ∅ Z)) =
      taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false Z := by
    rw [map_sub]
    have hzero : taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (algebraMap ℂ (Algebra (taylorJetDim N))
        (basis.coord ∅ Z)) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, taylorTrimLinearOrdered_one, smul_zero]
    rw [hzero, sub_zero]
  have hv : scalarPart (P.pureLocalStepArgument c0 t k L) ≠ 0 := by
    rw [hvac]
    exact Complex.exp_ne_zero _
  have hZeven S (hS : basis.repr Z S ≠ 0) : Even S.card :=
    siteLogSum_even_of_even C Y (by simpa only [Module.Basis.coord_apply] using heven) S
      (by simpa only [Module.Basis.coord_apply] using hS)
  have hTrimEven := taylorTrimLinearOrdered_irrelevant_of_even c0 L k taylorTrimLegLexRank Z hZeven
  let U := Z - algebraMap ℂ (Algebra (taylorJetDim N)) (basis.coord ∅ Z)
  let loc := finiteLocalValues c0 L (taylorGridAverage c0 L N
    (taylorJetReadout c0 L N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank true U)))
  have hex : ∃ a : LocalValues,
      (((0,0) : ℤ × ℤ) ∈ irModes c0 L → (-1,0) ∈ irModes c0 L →
        (0,-1) ∈ irModes c0 L → (-1,-1) ∈ irModes c0 L → a = loc) ∧
      projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
        projectPureLocalModes (lowShellModes c0 L (k+1))
          (taylorJetReadout c0 L N I' + localValuesPolynomial c0 L a) := by
    by_cases h : ((0,0) : ℤ × ℤ) ∈ irModes c0 L ∧ (-1,0) ∈ irModes c0 L ∧
        (0,-1) ∈ irModes c0 L ∧ (-1,-1) ∈ irModes c0 L
    · refine ⟨loc,fun _ _ _ _ => rfl,?_⟩
      have ha := (P.pureLocalPotential_succ_eq_averagedOrderedJets_of_summable
        c0 hc t k hL hN hgrid h.1 h.2.1 h.2.2.1 h.2.2.2 hscalar Y hrep ht hch hsum).2
      change _ = projectPureLocalModes _
        (taylorJetReadout c0 L N
          (taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false U)) +
            localValuesPolynomial c0 L loc) at ha
      exact ha.trans (by rw [show _ = I' from congrArg (taylorJetGridAverage N) hZ])
    · refine ⟨r',fun h₀ h₁ h₂ h₃ => (h ⟨h₀,h₁,h₂,h₃⟩).elim,?_⟩
      change _ = projectPureLocalModes _
        (taylorJetReadout c0 L N
          (taylorJetGridAverage N (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false U)) +
            localValuesPolynomial c0 L r') at hr'
      exact hr'.trans (by rw [show _ = I' from congrArg (taylorJetGridAverage N) hZ])
  obtain ⟨r'',hr'',hsplit'⟩ := hex
  refine ⟨hv,scalarPart_logNormalized hv,hsum,r'',hr'',hsplit',?_,?_,?_,?_⟩
  · exact taylorJetGridAverage_irrelevant_of_support _ hTrimEven
  · intro a
    exact taylorJetTranslate_gridAverage_of_even hN a _
      (fun S hS => (hTrimEven S (by simpa only [Module.Basis.coord_apply] using hS)).1)
  · intro u
    have hchZ : siteScaleBy (taylorJetChiralWeight u) Z = Z := by
      have hh := P.taylorJetLogSum_chiral_of_summable c0 hL.ne' hN k z u Y hsum
      rw [hch u] at hh
      exact hh.symm
    exact taylorJetGridAverage_chiral_of_invariant u _
      (taylorTrimLinearOrdered_remainder_chiral_of_invariant taylorTrimLegLexRank u c0 L k Z hchZ)
  · intro ζ hζ g
    rw [siteRescaleEven_taylorJetGridAverage]
    exact (hstep' ζ hζ).2 g

/-- A projected Taylor representative satisfying the activity and
symmetry bounds yields a projected representative at the next scale.
The constants of the irrelevant estimate are independent of both
scales and volume. The finite local correction is charged to the
quadratic tail with its own activity budget. The irrelevant output is
the explicit averaged ordered trim of the convergent shell series. -/
theorem pureLocalPotential_succ_orderedTaylorSplit_of_restartBounds
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧
      ∀ κ ∈ Set.Ioc 0 κmax, ∃ ρmin : ℝ, 1 ≤ ρmin ∧ ∀ ρ ≥ ρmin,
        ∃ ε q B : ℝ, 0 < ε ∧ 0 < q ∧ q < 1 ∧ 0 < B ∧
          ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L → ∀ {N : ℕ}, 0 < N →
          L ≤ N * (Real.pi / c0) →
          (∀ n ∈ irModes c0 L, 4 * |n.1| < N ∧ 4 * |n.2| < N) →
          ∀ (t : ℝ) (I : Algebra (taylorJetDim N)) (r : LocalValues),
          scalarPart (P.pureLocalPotential c0 t k L) = 0 →
          projectPureLocalModes (lowShellModes c0 L k) (P.pureLocalPotential c0 t k L) =
            projectPureLocalModes (lowShellModes c0 L k)
              (taylorJetReadout c0 L N I + localValuesPolynomial c0 L r) →
          let s := limitLocalValues c0 (P.pureLocalPotential c0 t k)
          let z := P.pureLocalScalarRatio c0 t k
          let V := siteRescaleEven (1+z)⁻¹ I
          let W := siteRescaleEven (1+z)⁻¹ (taylorJetLocalPolynomial L N (localValuesDifference r s))
          let Q := ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N
          let Y := (V+W) + Q
          ‖z‖ ≤ 1/2 →
          (∀ a, taylorJetTranslate a I = I) →
          (∀ u, siteScaleBy (taylorJetChiralWeight u) I = I) →
          (∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
            Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
              ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) →
          ∀ δ e : ℝ, 0 ≤ δ → 0 ≤ e → δ + |t| * ρ^4 + e ≤ ε →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ V g ≤ ENNReal.ofReal (δ*(L/N)^2)) →
          (∀ g, taylorJetDiameterPhysicalActivity L N k κ ρ W g ≤ ENNReal.ofReal (e*(L/N)^2)) →
          let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
            (P.shellCovariance c0 L k z)
          let I' := taylorJetGridAverage N
            (taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false (siteLogSum C Y))
          scalarPart (P.pureLocalStepArgument c0 t k L) ≠ 0 ∧
          scalarPart (P.pureLocalPotential c0 t (k+1) L) = 0 ∧
          (∀ S, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord S
            (siteLogCoefficient C Y n)‖) ∧
          ∃ r' : LocalValues,
            projectPureLocalModes (lowShellModes c0 L (k+1)) (P.pureLocalPotential c0 t (k+1) L) =
              projectPureLocalModes (lowShellModes c0 L (k+1))
                (taylorJetReadout c0 L N I' + localValuesPolynomial c0 L r') ∧
            (∀ S, (monomialBasis (taylorJetDim N)).repr I' S ≠ 0 →
              Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
                ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2) ∧
            (∀ a, taylorJetTranslate a I' = I') ∧
            (∀ u, siteScaleBy (taylorJetChiralWeight u) I' = I') ∧
            ∀ ζ : ℂ, ‖ζ-1‖ ≤ 1/96 → ∀ g,
              taylorJetDiameterPhysicalActivity L N (k+1) κ ρ (siteRescaleEven ζ⁻¹ I') g ≤
                ENNReal.ofReal ((q*δ + B*(δ + |t| * ρ^4 + e)^2)*(L/N)^2) := by
  obtain ⟨κmax,hκmax,hstep⟩ :=
    P.pureLocalPotential_succ_orderedTaylorSplit_with_anchoredReadout_of_restartBounds c0 hc
  refine ⟨κmax,hκmax,?_⟩
  intro κ hκ
  obtain ⟨ρmin,hρmin,hstep⟩ := hstep κ hκ
  refine ⟨ρmin,hρmin,?_⟩
  intro ρ hρ
  obtain ⟨ε,q,B,hε,hq,hq1,hB,hstep⟩ := hstep ρ hρ
  refine ⟨ε,q,B,hε,hq,hq1,hB,?_⟩
  intro k L hsize N hN hm hgrid t I r hv hsplit s z V W Q Y hz hIt hIch hI
    δ e hδ he hsmall hV hW C I'
  obtain ⟨hv',hs',hS,r',_,hsplit',hI',ht',hch',hn'⟩ :=
    hstep k hsize hN hm hgrid t I r hv hsplit hz hIt hIch hI δ e hδ he hsmall hV hW
  exact ⟨hv',hs',hS,r',hsplit',hI',ht',hch',hn'⟩

end TiltedIsing.Impl.Reference.GMT20Parameters

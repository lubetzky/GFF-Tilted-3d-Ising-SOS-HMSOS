-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCoherentPrefix
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorShellValence
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterVacuum
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalInputBound
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSectorTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorActivityQuartic
import all TiltedIsing.Impl.Reference.GMT17PureLocalCarryNorm
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorEvenLog
import Mathlib.Tactic

/-! # The common-grid comparison of actual signed prefixes

The planar recursion uses the finite local correction taken from the
actual torus coefficients. The intermediate restart uses the planar
incoming coefficients and the torus covariance.
-/

public section
noncomputable section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- The finite local input correction, shared by both restarts. -/
@[expose] def taylorActualLocalCorrection (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    LocalValues :=
  let V := P.pureLocalPotential c0 t k
  localValuesDifference
    (localValuesDifference (finiteLocalValues c0 L (V L))
      (finiteLocalValues c0 L (taylorJetReadout c0 L N (P.taylorActualRawPrefix c0 t L N k))))
    (limitLocalValues c0 V)

/-- The actual remainder including its incoming field normalization. -/
@[expose] def taylorActualNormalizedPrefix (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    Algebra (taylorJetDim N) :=
  siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹ (P.taylorActualRawPrefix c0 t L N k)

/-- Complete the normalized remainder by the common local correction and the
prescribed quartic. -/
@[expose] def taylorPrefixInputWith (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ)
    (I : Algebra (taylorJetDim N)) : Algebra (taylorJetDim N) :=
  I + siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹
    (taylorJetLocalPolynomial L N (P.taylorActualLocalCorrection c0 t L N k)) +
    ((t : ℂ) * ((L : ℂ)/N)^2) • taylorJetQuartic N

/-- With the actual remainder, the shared completion is exactly the actual
signed integrand. -/
theorem taylorPrefixInputWith_actual (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k) =
      P.taylorActualPrefixInput c0 t L N k := by
  simp only [taylorPrefixInputWith, taylorActualNormalizedPrefix, taylorActualLocalCorrection,
    taylorActualPrefixInput, taylorActualCompleteInput, map_add]
  exact add_comm _ _

/-- The restart field of the signed recurrence is the actual normalized
prefix with its local correction and prescribed quartic adjoined. -/
theorem taylorActualNormalizedPrefix_succ
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    P.taylorActualNormalizedPrefix c0 t L N (k+1) =
      P.taylorOrderedSignedRestart c0 L N k (P.pureLocalScalarRatio c0 t k)
        (1 + P.pureLocalScalarRatio c0 t (k+1))
        (P.taylorPrefixInputWith c0 t L N k (P.taylorActualNormalizedPrefix c0 t L N k)) := by
  rw [P.taylorPrefixInputWith_actual, taylorActualNormalizedPrefix,
    P.taylorActualRawPrefix_normalized_succ]

/-- Evolve the signed planar coefficients from zero, keeping the same
normalization ratios and complete local data as the actual torus history. -/
@[expose] def taylorNormalizedPlanarPrefix (P : GMT20Parameters) (c0 t L : ℝ) (N : ℕ) :
    ℕ → Algebra (taylorJetDim N)
  | 0 => 0
  | k+1 =>
    P.taylorOrderedPlanarRestart c0 L N k (P.pureLocalScalarRatio c0 t k)
      (1 + P.pureLocalScalarRatio c0 t (k+1))
      (P.taylorPrefixInputWith c0 t L N k (P.taylorNormalizedPlanarPrefix c0 t L N k))

private theorem physicalActivity_mono_spatial (L : ℝ) (N k : ℕ) {b κ : ℝ} (h : b ≤ κ)
    (ρ : ℝ) (Y : Algebra (taylorJetDim N)) (g : Fin (2*taylorJetDim N)) :
    taylorJetDiameterPhysicalActivity L N k b ρ Y g ≤
      taylorJetDiameterPhysicalActivity L N k κ ρ Y g := by
  unfold taylorJetDiameterPhysicalActivity rootedJetActivity
  refine Finset.sum_le_sum fun S _ => mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
  unfold taylorJetDiameterWeight
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)))

private theorem planarOrder_even_of_even
    (P : GMT20Parameters) (c0 L : ℝ) (N k : ℕ) (z : ℂ) (r : ℕ)
    (Y : Algebra (taylorJetDim N)) (S : Finset (Fin (2*taylorJetDim N)))
    (hS : ¬Even S.card) :
    (monomialBasis (taylorJetDim N)).coord S
      (P.taylorSupportPlanarOrder c0 L N k z r Y (taylorCommonGridAnchor L N k r)) = 0 := by
  classical
  unfold taylorSupportPlanarOrder
  rw [map_smul, map_sum]
  suffices h : (∑ U, (monomialBasis (taylorJetDim N)).coord S
      (if ∀ i, (U i).Nonempty ∧ Even (U i).card ∧
          taylorCommonGridAnchor L N k r U i ∈ (U i).image (fun g =>
            (scaleOneTaylorLiftSite L k ((taylorJetEquiv N).symm (genSite g))).position)
        then (∏ i, (monomialBasis (taylorJetDim N)).repr Y (U i)) •
          ∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
            balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
              (P.taylorTupleLiftIntegrand c0 L N k z U E (taylorCommonGridAnchor L N k r U))
        else 0)) = 0 by rw [h, smul_zero]
  apply Finset.sum_eq_zero
  intro U _
  split_ifs with hU
  · rw [map_smul, map_sum]
    suffices h : (∑ E : BalancedWickChoice (genBlack ∘ tupleGen U),
        (monomialBasis (taylorJetDim N)).coord S
          (balancedWickSum (tupleFamily U) E (fun o => Pi.single (tupleGen U o) 1)
            (P.taylorTupleLiftIntegrand c0 L N k z U E (taylorCommonGridAnchor L N k r U)))) = 0 by
      rw [h, smul_zero]
    apply Finset.sum_eq_zero
    intro E _
    have he' (T : Finset (Fin (r+1))) : Even (∑ i ∈ T, (U i).card) := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert i T hi ih =>
        rw [Finset.sum_insert hi]
        exact (hU i).2.1.add ih
    have he := he' Finset.univ
    let role := firstTreeChoiceRole (genBlack ∘ tupleGen U) E.val
    have hc := Fintype.card_congr (firstTreeBalancedRoleEnum role E.property)
    simp only [Fintype.card_fin] at hc
    have hcard : S.card ≠ firstTreeRoleCount role .external := by
      intro h
      apply hS
      obtain ⟨n, hn⟩ := he
      exact ⟨n - firstTreeRoleCount role .fastBlack, by omega⟩
    unfold balancedWickSum
    rw [map_smul, coord_ιMulti_eq_zero_of_card_ne _ hcard, smul_zero]
  · exact map_zero _

private theorem prefixInput_nonempty_even
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) (I : Algebra (taylorJetDim N))
    (hI : ∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 → S.Nonempty ∧ Even S.card)
    (S : Finset (Fin (2*taylorJetDim N)))
    (hS : (monomialBasis (taylorJetDim N)).repr (P.taylorPrefixInputWith c0 t L N k I) S ≠ 0) :
    S.Nonempty ∧ Even S.card := by
  let r := P.taylorActualLocalCorrection c0 t L N k
  let m := monomialBasis (taylorJetDim N)
  have hW (h : m.repr (taylorJetLocalPolynomial L N r) S ≠ 0) : S.Nonempty ∧ Even S.card := by
    rcases taylorJetLocalPolynomial_card_of_repr_ne_zero L N r S h with h2 | h4
    · exact ⟨Finset.card_pos.mp (by omega), by rw [h2]; decide⟩
    · exact ⟨Finset.card_pos.mp (by omega), by rw [h4]; decide⟩
  have hQ (h : m.repr (taylorJetQuartic N) S ≠ 0) : S.Nonempty ∧ Even S.card := by
    have h4 := taylorJetQuartic_card_of_repr_ne_zero N S h
    exact ⟨Finset.card_pos.mp (by omega), by rw [h4]; decide⟩
  by_contra h
  apply hS
  have h0 : m.repr I S = 0 := not_not.mp (mt (hI S) h)
  change m.repr (I + siteRescaleEven (1 + P.pureLocalScalarRatio c0 t k)⁻¹
    (taylorJetLocalPolynomial L N r) + ((t : ℂ)*((L : ℂ)/N)^2) • taylorJetQuartic N) S = 0
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, m,
    repr_siteRescaleEven, show (monomialBasis (taylorJetDim N)).repr I S = 0 from h0,
    show (monomialBasis (taylorJetDim N)).repr (taylorJetLocalPolynomial L N r) S = 0
      from not_not.mp (mt hW h),
    show (monomialBasis (taylorJetDim N)).repr (taylorJetQuartic N) S = 0
      from not_not.mp (mt hQ h), smul_zero, mul_zero, add_zero]

private theorem actualPlanarPrefix_irrelevant
    (P : GMT20Parameters) (c0 t L : ℝ) (N k : ℕ) :
    ∀ I ∈ ({P.taylorActualNormalizedPrefix c0 t L N k,
      P.taylorNormalizedPlanarPrefix c0 t L N k} : Set (Algebra (taylorJetDim N))),
      ∀ S, (monomialBasis (taylorJetDim N)).repr I S ≠ 0 →
        Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
          ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
  induction k with
  | zero =>
    intro I hI S
    rcases hI with hI | hI <;> subst I
    · simp [taylorActualNormalizedPrefix,taylorActualRawPrefix]
    · simp [taylorNormalizedPlanarPrefix]
  | succ k ih =>
    let z := P.pureLocalScalarRatio c0 t
    let ζ : ℂ := 1 + z (k+1)
    let f := taylorJetGeneratorScale N k
    let m := monomialBasis (taylorJetDim N)
    let I := P.taylorActualNormalizedPrefix c0 t L N k
    let A := P.taylorNormalizedPlanarPrefix c0 t L N k
    let Y := P.taylorPrefixInputWith c0 t L N k I
    let Y' := P.taylorPrefixInputWith c0 t L N k A
    let C := siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.shellCovariance c0 L k (z k))
    let Q := fun r => P.taylorSupportPlanarOrder c0 L N k (z k) r (siteScaleBy f Y')
      (taylorCommonGridAnchor L N k r)
    let R := taylorTrimLinearOrdered (N := N) c0 L k taylorTrimLegLexRank false
    have hfinish (Z : Algebra (taylorJetDim N))
        (hZ : ∀ S, m.repr Z S ≠ 0 → Even S.card) :=
      taylorJetGridAverage_irrelevant_of_support (siteRescaleEven ζ⁻¹ (R Z))
        (fun S h => taylorTrimLinearOrdered_irrelevant_of_even c0 L k taylorTrimLegLexRank Z hZ S
          (by intro h0; exact h (by simp only [repr_siteRescaleEven, show R Z =
            taylorTrimLinearOrdered c0 L k taylorTrimLegLexRank false Z from rfl,h0,mul_zero])))
    intro F hF
    rcases hF with hF | hF <;> subst F
    · rw [P.taylorActualNormalizedPrefix_succ]
      apply hfinish (siteLogSum C Y)
      simp only [← Module.Basis.coord_apply]
      apply siteLogSum_even_of_even
      intro S hS
      exact (prefixInput_nonempty_even P c0 t L N k I
        (fun U h => by
          obtain ⟨he,h2,-⟩ := ih I (Or.inl rfl) U h
          exact ⟨Finset.card_pos.mp (by omega),he⟩) S
        (by simpa only [Module.Basis.coord_apply] using hS)).2
    · change ∀ S, m.repr (taylorJetGridAverage N (siteRescaleEven ζ⁻¹
        (R (siteScaleBy (fun i => (f i)⁻¹) (basisTsum m Q))))) S ≠ 0 → _
      apply hfinish
      intro S hS
      by_contra hOdd
      apply hS
      rw [← Module.Basis.coord_apply, coord_siteScaleBy, coord_basisTsum]
      have hz r : m.coord S (Q r) = 0 := planarOrder_even_of_even P c0 L N k (z k) r _ S hOdd
      change (∏ i ∈ S, (f i)⁻¹) * (∑' r, m.coord S (Q r)) = 0
      simp only [hz, tsum_zero, mul_zero]

/-- The signed response and shell fields follow from a strong activity
budget on the two complete inputs. Both prefixes preserve localized
support. All constants are selected before the prefix length
and volume. This is a conditional estimate. -/
theorem taylorActualPlanarDefect_finiteSize_le_of_activity_and_valenceFloor
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {κcap : ℝ} (hκcap : 0 < κcap) (valenceFloor : ℝ → ℝ) (ρmin : ℝ) :
    ∃ κ b R δ D : ℝ, 0 < κ ∧ κ ≤ κcap ∧ 0 < b ∧ b ≤ κ ∧ 1 ≤ R ∧ valenceFloor κ ≤ R ∧
      0 < δ ∧ 0 ≤ D ∧
      ∃ ρ : ℝ, 1 ≤ ρ ∧ ρmin ≤ ρ ∧ ρ ≤ R ∧
      ∀ (t L : ℝ) (N J : ℕ), 0 < N → (2 : ℝ)^J ≤ L → L ≤ N*(Real.pi/c0) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        let I := P.taylorActualNormalizedPrefix c0 t L N
        let A := P.taylorNormalizedPlanarPrefix c0 t L N
        let Y k := P.taylorPrefixInputWith c0 t L N k (I k)
        let Y' k := P.taylorPrefixInputWith c0 t L N k (A k)
        (∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ R (Y k) g ≤
          ENNReal.ofReal (δ*(L/N)^2) ∧ taylorJetDiameterPhysicalActivity L N k κ R (Y' k) g ≤
          ENNReal.ofReal (δ*(L/N)^2)) →
        ∀ j ≤ J, ∀ {M : ℝ}, 0 < M → M*(2 : ℝ)^J ≤ L → ∀ g,
          taylorJetDiameterPhysicalActivity L N j b ρ (I j - A j) g ≤
            ENNReal.ofReal ((D / M^2)*(L/N)^2) := by
  let H := Real.pi/c0
  have hH : 0 ≤ H := (div_pos Real.pi_pos hc).le
  obtain ⟨κs,hκs,hshell⟩ := P.taylorCommonGridShell_le_uniform_valence c0 hc hH
  obtain ⟨κr,hκr,hresponse⟩ := P.taylorCommonGridResponse_le_of_sharedLocal c0 hc
  let κ := min κcap (min κs κr)
  have hκ : 0 < κ := lt_min hκcap (lt_min hκs hκr)
  obtain ⟨b,hb,hbκ,hshell⟩ := hshell κ ⟨hκ,(min_le_right _ _).trans (min_le_left _ _)⟩
  obtain ⟨ρr,hρr,hresponse⟩ := hresponse b ⟨hb,hbκ.trans
    ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨ρv,εv,hρv,hεv,hsum⟩ := P.summable_taylorJet_log_of_diameterActivity c0 hc
  let ρ := max 2 (max ρr (max ρv ρmin))
  have hρ2 : 2 ≤ ρ := le_max_left _ _
  have hρ : 1 ≤ ρ := by linarith
  obtain ⟨Rs,εs,B,hRs,hεs,hB,hshell⟩ := hshell ρ (by linarith)
  obtain ⟨εr,q,hεr,hq,hq1,hresponse⟩ := hresponse ρ
    ((le_max_left _ _).trans (le_max_right _ _))
  let δ := min εs (min εr εv)
  let R := max (max Rs ρ) (valenceFloor κ)
  have hδ : 0 < δ := lt_min hεs (lt_min hεr hεv)
  have hδs : δ ≤ εs := min_le_left _ _
  have hδr : δ ≤ εr := (min_le_right _ _).trans (min_le_left _ _)
  have hδv : δ ≤ εv := (min_le_right _ _).trans (min_le_right _ _)
  have hRρ : ρ ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hBR : 0 ≤ B*δ := mul_nonneg hB.le hδ.le
  obtain ⟨D,hD,hscalar⟩ := taylorDyadicDefect_le_of_step hq.le (by linarith) hBR
  refine ⟨κ,b,R,δ,D,hκ,min_le_left _ _,hb,hbκ,hρ.trans hRρ,le_max_right _ _,hδ,hD,
    ρ,hρ,(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),hRρ,?_⟩
  intro t L N J hN hJ hm hz I A Y Y' hact
  have hI k S (hS : (monomialBasis (taylorJetDim N)).repr (I k - A k) S ≠ 0) :
      Even S.card ∧ 2 ≤ S.card ∧ shortMemoryLocalizationGain S.card ≤
        ∑ i ∈ S, taylorJetDegree ((taylorJetEquiv N).symm (genSite i)).2 := by
    by_cases h : (monomialBasis (taylorJetDim N)).repr (I k) S = 0
    · exact actualPlanarPrefix_irrelevant P c0 t L N k (A k) (Or.inr rfl) S
        (by intro h'; exact hS (by simp only [map_sub,Finsupp.sub_apply,h,h',sub_zero]))
    · exact actualPlanarPrefix_irrelevant P c0 t L N k (I k) (Or.inl rfl) S h
  have hEven k S (h : (monomialBasis (taylorJetDim N)).repr (Y k) S ≠ 0 ∨
      (monomialBasis (taylorJetDim N)).repr (Y' k) S ≠ 0) : S.Nonempty ∧ Even S.card := by
    rcases h with h | h
    · exact prefixInput_nonempty_even P c0 t L N k (I k) (fun U hU => by
        obtain ⟨he,h2,-⟩ := actualPlanarPrefix_irrelevant P c0 t L N k (I k) (Or.inl rfl) U hU
        exact ⟨Finset.card_pos.mp (by omega),he⟩) S h
    · exact prefixInput_nonempty_even P c0 t L N k (A k) (fun U hU => by
        obtain ⟨he,h2,-⟩ := actualPlanarPrefix_irrelevant P c0 t L N k (A k) (Or.inr rfl) U hU
        exact ⟨Finset.card_pos.mp (by omega),he⟩) S h
  let z := P.pureLocalScalarRatio c0 t
  let ζ k := 1 + z (k+1)
  let common : ℕ → Algebra (taylorJetDim N)
    | 0 => 0
    | k+1 => P.taylorOrderedSignedRestart c0 L N k (z k) (ζ k) (Y' k)
  have hLp : 0 < L := (by positivity : 0 < (2 : ℝ)^J).trans_le hJ
  have hsize (k : ℕ) (hk : k < J) : (2 : ℝ)^k ≤ L :=
    (pow_le_pow_right₀ (by norm_num) hk.le).trans hJ
  have hzHalf k (hk : k < J) : ‖z k‖ ≤ 1/2 := (hz k hk.le).trans (by norm_num)
  have hζ k (hk : k < J) : ‖ζ k - 1‖ ≤ 1/96 := by
    simpa only [ζ,add_sub_cancel_left] using hz (k+1) (Nat.succ_le_of_lt hk)
  have hsmall k (F : Algebra (taylorJetDim N))
      (hF : ∀ g, taylorJetDiameterPhysicalActivity L N k κ R F g ≤
        ENNReal.ofReal (δ*(L/N)^2)) g :
      taylorJetDiameterPhysicalActivity L N k b ρ F g ≤ ENNReal.ofReal (δ*(L/N)^2) :=
    (physicalActivity_mono_spatial L N k hbκ ρ F g).trans
      ((taylorJetDiameterPhysicalActivity_mono_valence L N k κ (by positivity) hRρ F g).trans (hF g))
  have hlog k (hk : k < J) (F : Algebra (taylorJetDim N))
      (hF : ∀ S, (monomialBasis (taylorJetDim N)).repr F S ≠ 0 → S.Nonempty ∧ Even S.card)
      (hA : ∀ g, taylorJetDiameterPhysicalActivity L N k b ρ F g ≤ ENNReal.ofReal (δ*(L/N)^2)) :=
    hsum ρ ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) b hb.le (z k) (hzHalf k hk)
      k hLp hN hm F (by
        by_contra h
        exact Finset.not_nonempty_empty (hF ∅ h).1)
      (fun S h => (hF S h).2)
      (fun g => (hA g).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hδv (sq_nonneg _))))
  have hstep : TaylorPhysicalStepInputs P c0 L N J b ρ q (B*δ) z ζ Y I A common := by
    constructor
    · intro k _
      exact P.taylorActualNormalizedPrefix_succ c0 t L N k
    · intro k hk e he hprev g
      have hY S h := hEven k S (Or.inl h)
      have hY' S h := hEven k S (Or.inr h)
      have hA g := hsmall k (Y k) (fun i => (hact k hk i).1) g
      have hA' g := hsmall k (Y' k) (fun i => (hact k hk i).2) g
      exact hresponse k (hsize k hk) hN hm (hzHalf k hk) (hζ k hk)
        ((t : ℂ)*((L : ℂ)/N)^2) (P.taylorActualLocalCorrection c0 t L N k) (I k) (A k)
        (hI k) (fun S h => (hY S h).2) (fun S h => (hY' S h).2)
        (hlog k hk (Y k) hY hA) (hlog k hk (Y' k) hY' hA')
        (fun i => (hA i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδr (sq_nonneg _))))
        (fun i => (hA' i).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδr (sq_nonneg _))))
        e he hprev g
    · intro k hk g
      have hY' S h := hEven k S (Or.inr h)
      have hA' g := hsmall k (Y' k) (fun i => (hact k hk i).2) g
      have hm' : (L / (2 : ℝ)^k) / N ≤ H := by
        have h := (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr (by simpa only [H,mul_comm] using hm)
        exact (div_le_div_of_nonneg_right (div_le_self hLp.le (one_le_pow₀ (by norm_num)))
          (Nat.cast_nonneg _)).trans h
      exact hshell hLp hN k (hzHalf k hk) (hζ k hk) (hsize k hk) hm' (Y' k) hY'
        hδ.le hδs
        (fun i => (taylorJetDiameterPhysicalActivity_mono_valence L N k κ
          (zero_le_one.trans hRs) ((le_max_left _ _).trans (le_max_left _ _)) _ i).trans (hact k hk i).2)
        (hlog k hk (Y' k) hY' hA') g
  let e : ℕ → ℝ := fun j => Nat.rec 0 (fun k a => q*a + (B*δ)*((2 : ℝ)^(k+1)/L)^2) j
  have hes : ∀ j < J, e (j+1) ≤ q*e j + (B*δ)*((2 : ℝ)^(j+1)/L)^2 :=
    fun _ _ => le_rfl
  have he : ∀ j, 0 ≤ e j := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      change 0 ≤ q*e j + (B*δ)*((2 : ℝ)^(j+1)/L)^2
      positivity
  have hmass : ∀ j ≤ J, ∀ g, taylorJetDiameterPhysicalActivity L N j b ρ (I j - A j) g ≤
        ENNReal.ofReal (e j*(L/N)^2) := by
    intro j hj
    induction j with
    | zero =>
      intro g
      simp [I,A,e,taylorActualNormalizedPrefix,taylorActualRawPrefix,taylorNormalizedPlanarPrefix,
        taylorJetDiameterPhysicalActivity,rootedJetActivity]
    | succ j ih =>
      exact P.taylorPhysicalStepRecurrence_of_inputs c0 L N J b ρ q (B*δ) z ζ Y I A common
        hq.le hBR hstep j (Nat.lt_of_succ_le hj) (e j) (he j) (ih (Nat.le_of_succ_le hj))
  intro j hj M hM hML g
  exact (hmass j hj g).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((hscalar hLp e J le_rfl hes j hj).2 hM hML) (sq_nonneg _)))

/-- The signed response and shell fields follow from a strong activity
budget on the two complete inputs. Both prefixes preserve localized
support. All constants are selected before the prefix length
and volume. This is a conditional estimate. -/
theorem taylorActualPlanarDefect_finiteSize_le_of_activity
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0)
    {κcap : ℝ} (hκcap : 0 < κcap) (valenceFloor : ℝ → ℝ) :
    ∃ κ b R δ D : ℝ, 0 < κ ∧ κ ≤ κcap ∧ 0 < b ∧ 1 ≤ R ∧ valenceFloor κ ≤ R ∧
      0 < δ ∧ 0 ≤ D ∧
      ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ ≤ R ∧
      ∀ (t L : ℝ) (N J : ℕ), 0 < N → (2 : ℝ)^J ≤ L → L ≤ N*(Real.pi/c0) →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        let I := P.taylorActualNormalizedPrefix c0 t L N
        let A := P.taylorNormalizedPlanarPrefix c0 t L N
        let Y k := P.taylorPrefixInputWith c0 t L N k (I k)
        let Y' k := P.taylorPrefixInputWith c0 t L N k (A k)
        (∀ k < J, ∀ g, taylorJetDiameterPhysicalActivity L N k κ R (Y k) g ≤
          ENNReal.ofReal (δ*(L/N)^2) ∧ taylorJetDiameterPhysicalActivity L N k κ R (Y' k) g ≤
          ENNReal.ofReal (δ*(L/N)^2)) →
        ∀ j ≤ J, ∀ {M : ℝ}, 0 < M → M*(2 : ℝ)^J ≤ L → ∀ g,
          taylorJetDiameterPhysicalActivity L N j b ρ (I j - A j) g ≤
            ENNReal.ofReal ((D / M^2)*(L/N)^2) := by
  obtain ⟨κ,b,R,δ,D,hκ,hcap,hb,_,hR,hfloor,hδ,hD,ρ,hρ,_,hρR,h⟩ :=
    P.taylorActualPlanarDefect_finiteSize_le_of_activity_and_valenceFloor c0 hc hκcap valenceFloor 1
  exact ⟨κ,b,R,δ,D,hκ,hcap,hb,hR,hfloor,hδ,hD,ρ,hρ,hρR,h⟩

end TiltedIsing.Impl.Reference.GMT20Parameters
end

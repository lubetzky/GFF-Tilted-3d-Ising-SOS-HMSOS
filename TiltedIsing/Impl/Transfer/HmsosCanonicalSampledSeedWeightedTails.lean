-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedSummation
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledSeedTailDiameter
import Mathlib.Tactic

/-! # Recombining the diameter-weighted source tails with the regular ultraviolet row -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical ENNReal

/-- Finite regular error and exceptional mass, together with an absolutely
summable planar row, imply absolute summability of the torus row. The
regular planar fibres partition the embedded small inputs. -/
theorem hmsosSampledUVTorusRow_summable_of_fibreDefect_and_exceptional
    {I J : Type*} (torus : I → ℂ) (plane : J → ℂ) (regular : Set I) (small : Set J)
    (project : small → regular) (hp : Summable (fun j => ‖plane j‖))
    (hr : (∑' i : regular, ENNReal.ofReal
      ‖torus i.val - ∑' j : project ⁻¹' {i}, plane j.val.val‖) ≠ ⊤)
    (ht : (∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val‖) ≠ ⊤) :
    Summable (fun i => ‖torus i‖) := by
  let p (j : small) := plane j.val
  let fibre (i : regular) := ∑' j : project ⁻¹' {i}, p j.val
  have hsmall : Summable (fun j => ‖p j‖) := hp.comp_injective Subtype.val_injective
  have hf := (summable_sigma_of_nonneg
    (f := fun z : Σ i : regular, project ⁻¹' {i} => ‖p z.2.val‖)
    (fun _ => norm_nonneg _)).mp ((Equiv.sigmaFiberEquiv project).summable_iff.mpr hsmall)
  have hfibre : Summable (fun i => ‖fibre i‖) :=
    hf.2.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      norm_tsum_le_tsum_norm (hsmall.comp_injective Subtype.val_injective))
  have herror : Summable (fun i : regular => ‖torus i.val - fibre i‖) :=
    (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _) hr le_rfl).1
  have hregular : Summable (fun i : regular => ‖torus i.val‖) :=
    (herror.add hfibre).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => by
      simpa only [Pi.add_apply, sub_add_cancel] using
        (norm_add_le (torus i.val - fibre i) (fibre i)))
  have hregFinite : (∑' i : regular, ENNReal.ofReal ‖torus i.val‖) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hregular]
    exact ENNReal.ofReal_ne_top
  have hall : (∑' i, ENNReal.ofReal ‖torus i‖) ≠ ⊤ := by
    rw [← ENNReal.summable.tsum_add_tsum_compl (s := regular) ENNReal.summable]
    exact ENNReal.add_ne_top.mpr ⟨hregFinite, ht⟩
  exact (torusFirstStep_summable_of_ofReal_le (fun _ => norm_nonneg _) hall le_rfl).1

/-- The signed regular comparison in the diameter norm combines with the
three already diameter-weighted tails at their common degree weight.
The regular estimate is only used on the chosen exterior supports.
The smaller of the three rates is uniform in the torus and twist.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem hmsosSampledUVSeedSummedDefect_le_of_diameterRegular_and_weightedTails
    {T : RGTorusShape} (E : Finset CoefficientRgEdge) (a : ℝ)
    (out : Fin (2 * torusFirstStepSiteCount T) → QuotientHexVertex (rgPeriodLattice T.basis))
    (outputs : Finset (Finset (Fin (2 * torusFirstStepSiteCount T))))
    (torus : HmsosSampledUVTorusTuple T E → Finset (Fin (2 * torusFirstStepSiteCount T)) → ℂ)
    (plane : FirstTreeInputTupleIndex (FirstSourceFiniteInput E) →
      Finset (Fin (2 * torusFirstStepSiteCount T)) → ℂ)
    {q : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1) (cD : ℝ)
    (activity : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) →
      ℝ≥0∞)
    (edge : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hsymm : ∀ x z, edge x z = edge z x)
    {η δ K cr ct cp : ℝ} (hη : 0 < η) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hcr : 0 < cr) (hct : 0 < ct) (hcp : 0 < cp) :
    let support := torusFirstTreesInputSupport
      (T := T) (F := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
    let marks := E.image (fun e => quotientHex (rgPeriodLattice T.basis)
      (torusFirstStepSourceEdge e).1)
    let leg x : ℝ≥0∞ := if x ∈ marks then 1 else 0
    let mass (i : HmsosSampledUVTorusTuple T E) :=
      (ENNReal.ofReal (((i.1 + 1 : ℕ) : ℝ) * E.card + 2) *
        firstTreePatternTupleWeight support activity edge i.2 *
        ∑ v, ∑ x ∈ support (i.2 v), leg x) / ((i.1 + 1).factorial : ℝ≥0∞)
    let regular := hmsosSampledUVRegularTorusSet T E a
    let embedded := hmsosSampledUVEmbeddedPlanarSet T E
    let small := hmsosSampledUVSmallPlanarSet T E a
    let project := hmsosSampledUVRegularProjection T E a
    let lift (i : regular) U := ∑' j : project ⁻¹' {i}, plane j.val.val.val U
    let diameter U := Real.exp (cD * Real.sqrt
      (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    let weight U := q ^ U.card * diameter U
    let rate b := Real.exp (-b * Real.sqrt (T.scale : ℝ))
    let c := min cr (min ct cp)
    (∀ x, firstTreePatternSeries support
      (fun p => ENNReal.ofReal (Real.exp (η * (support p).card)) * activity p)
      edge x ≤ ENNReal.ofReal δ) →
    (∀ i : regular, (∑ U ∈ outputs, ENNReal.ofReal (diameter U) *
      ENNReal.ofReal ‖torus i.val U - lift i U‖) ≤ ENNReal.ofReal (K * rate cr) * mass i.val) →
    (∀ U ∈ outputs, Summable (fun i => ‖plane i U‖)) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(regularᶜ), ENNReal.ofReal ‖torus i.val U‖) ≤ ENNReal.ofReal (rate ct) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : {i : embedded // i.val ∉ small}, ENNReal.ofReal ‖plane i.val.val U‖) ≤
      ENNReal.ofReal (rate cp) →
    (∑ U ∈ outputs, ENNReal.ofReal (weight U) *
      ∑' i : ↥(embeddedᶜ), ENNReal.ofReal ‖plane i.val U‖) ≤ ENNReal.ofReal (rate cp) →
    0 < c ∧ (∀ U ∈ outputs, Summable (fun i => ‖torus i U‖)) ∧
    ENNReal.ofReal (∑ U ∈ outputs, weight U * ‖(∑' i, torus i U) - ∑' i, plane i U‖) ≤
      ENNReal.ofReal (rate c * (K * (((E.card : ℝ) / η + 2) * (δ * E.card)) + 3)) := by
  intro support marks leg mass regular embedded small project lift diameter weight rate c
    hroot hlocal hp ht hO hC
  have hweight (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : 0 < weight U :=
    mul_pos (pow_pos hq _) (Real.exp_pos _)
  have hwle (U : Finset (Fin (2 * torusFirstStepSiteCount T))) : weight U ≤ diameter U :=
    mul_le_of_le_one_left (Real.exp_nonneg _) (pow_le_one₀ hq.le hq₁)
  have hreg := hmsosSampledUVSeedRegularMass_le_of_rootedFibres E a outputs torus plane
    (fun U => ENNReal.ofReal (weight U)) activity edge hsymm hη hδ
    (mul_nonneg hK (Real.exp_nonneg _)) hroot (fun i =>
      (Finset.sum_le_sum fun U _ =>
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hwle U)) bot_le).trans (hlocal i))
  let A := ((E.card : ℝ) / η + 2) * (δ * E.card)
  have hfinite {f : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞} {B : ℝ}
      (h : (∑ U ∈ outputs, ENNReal.ofReal (weight U) * f U) ≤ ENNReal.ofReal B)
      (U : Finset (Fin (2 * torusFirstStepSiteCount T))) (hU : U ∈ outputs) : f U ≠ ⊤ := by
    intro hinf
    have hle := (Finset.single_le_sum (f := fun U => ENNReal.ofReal (weight U) * f U)
      (fun _ _ => bot_le) hU).trans h
    rw [hinf, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (hweight U)))] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  have htorus (U : _) (hU : U ∈ outputs) : Summable (fun i => ‖torus i U‖) :=
    hmsosSampledUVTorusRow_summable_of_fibreDefect_and_exceptional (fun i => torus i U)
      (fun j : embedded => plane j.val U) regular {j | j.val ∈ small} project
      ((hp U hU).comp_injective Subtype.val_injective) (hfinite hreg U hU) (hfinite ht U hU)
  have hcompare := hmsosSampledUVSeedSummedDefect_le_of_fibres_and_tails outputs torus plane
    regular embedded small project weight (fun U _ => (hweight U).le) htorus hp hreg ht hO hC
  refine ⟨lt_min hcr (lt_min hct hcp), htorus, hcompare.trans ?_⟩
  have hrate {b : ℝ} (hb : c ≤ b) : rate b ≤ rate c :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hb) (Real.sqrt_nonneg _))
  have hnonneg : 0 ≤ K * A := mul_nonneg hK (mul_nonneg
    (add_nonneg (div_nonneg (Nat.cast_nonneg _) hη.le) (by norm_num))
    (mul_nonneg hδ (Nat.cast_nonneg _)))
  have hrate_nonneg : 0 ≤ rate c := Real.exp_nonneg _
  calc
    ENNReal.ofReal ((K * rate cr) * A) + ENNReal.ofReal (rate ct) +
        ENNReal.ofReal (rate cp) + ENNReal.ofReal (rate cp) ≤
        ENNReal.ofReal (rate c * (K * A)) + ENNReal.ofReal (rate c) +
          ENNReal.ofReal (rate c) + ENNReal.ofReal (rate c) := by
      rw [show (K * rate cr) * A = rate cr * (K * A) by ring]
      exact add_le_add (add_le_add (add_le_add
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrate (min_le_left _ _)) hnonneg))
        (ENNReal.ofReal_le_ofReal (hrate ((min_le_right _ _).trans (min_le_left _ _)))))
        (ENNReal.ofReal_le_ofReal (hrate ((min_le_right _ _).trans (min_le_right _ _)))))
        (ENNReal.ofReal_le_ofReal (hrate ((min_le_right _ _).trans (min_le_right _ _))))
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hrate_nonneg hnonneg),
        ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hrate_nonneg hnonneg) hrate_nonneg),
        ← ENNReal.ofReal_add (add_nonneg
          (add_nonneg (mul_nonneg hrate_nonneg hnonneg) hrate_nonneg) hrate_nonneg)]
      all_goals first | exact hrate_nonneg | (congr 1; ring)

end TiltedIsing.Impl.Transfer

end

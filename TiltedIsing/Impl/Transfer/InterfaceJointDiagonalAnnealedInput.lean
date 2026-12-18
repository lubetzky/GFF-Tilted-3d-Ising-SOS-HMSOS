-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalAnnealed
public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalGeometricAnnealed
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalRealization
import TiltedIsing.Impl.Probability.JointLimitTVEvents

/-! # Annealed kernel input of the interface joint-limit criterion -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal InterfaceDiscreteMeasurable

private theorem interfaceJointLaw_annealedTV_le_smallWindow_of_markovKernel {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
    (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ)
    (K : Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
      (A → InterfaceKernelLawW)) [IsMarkovKernel K] :
    let law := interfaceJointLaw U β θ₁ θ₂ Θ n
    let P := (law : Measure InterfaceJointLimitConfiguration)
    letI : IsProbabilityMeasure P := law.property
    ∫ p, jointLimitTV (jointLimitConditional P A p.2)
      (K ((interfaceKernelLawPatch margin A r).restrict p.2)) ∂P ≤ 2 * A.card := by
  dsimp only
  let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
  let : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
  let B := interfaceKernelLawPatch margin A r
  by_cases hA : A = ∅
  · subst A
    have heq (p : InterfaceJointLimitConfiguration) :
        jointLimitConditional P (∅ : Finset (ℤ × ℤ)) p.2 = K (B.restrict p.2) := by
      let : IsProbabilityMeasure (K (B.restrict p.2)) := inferInstance
      apply Measure.ext fun E hE => ?_
      rcases E.eq_empty_or_nonempty with h | ⟨x, hx⟩
      · simp [h]
      · have h : E = Set.univ := Set.eq_univ_of_forall fun y => by
          rwa [Subsingleton.elim y x]
        simp [h]
    change (∫ p : InterfaceJointLimitConfiguration,
      jointLimitTV (jointLimitConditional P ∅ p.2) (K (B.restrict p.2)) ∂P) ≤ 2 * (∅ : Finset (ℤ × ℤ)).card
    simp only [heq, jointLimitTV, sub_self, abs_zero, tsum_zero, integral_zero,
      Finset.card_empty, Nat.cast_zero, mul_zero, le_refl]
  · have hcard : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have h1 : (1 : ℝ) ≤ A.card := by exact_mod_cast hcard
    calc
      _ ≤ ∫ _ : InterfaceJointLimitConfiguration, 2 * (A.card : ℝ) ∂P := ?_
      _ = _ := by simp
    apply integral_mono_of_nonneg
      (Eventually.of_forall fun _ => tsum_nonneg fun _ => abs_nonneg _) (integrable_const _)
    apply Eventually.of_forall
    intro p
    let μ := jointLimitConditional P A p.2
    let ν := K (B.restrict p.2)
    let : IsProbabilityMeasure ν := inferInstance
    have htv := jointLimitTV_toMeasure_le_two_mul μ.toPMF ν.toPMF 1 (fun E => by
      have hμ : μ.toPMF.toOuterMeasure E ≤ 1 :=
        (μ.toPMF.toOuterMeasure_apply_le_toMeasure_apply E).trans prob_le_one
      have hν : ν.toPMF.toOuterMeasure E ≤ 1 :=
        (ν.toPMF.toOuterMeasure_apply_le_toMeasure_apply E).trans prob_le_one
      have hm : (μ.toPMF.toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hμ)
      have hn : (ν.toPMF.toOuterMeasure E).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν)
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans hm,
        (sub_le_self _ ENNReal.toReal_nonneg).trans hn⟩)
    rw [Measure.toPMF_toMeasure, Measure.toPMF_toMeasure] at htv
    exact htv.trans (by linarith)

private theorem interfaceJointLaw_annealedTV_le_smallWindow {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
    (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ) :
    let law := interfaceJointLaw U β θ₁ θ₂ Θ n
    let P := (law : Measure InterfaceJointLimitConfiguration)
    letI : IsProbabilityMeasure P := law.property
    ∫ p, jointLimitTV (jointLimitConditional P A p.2)
      (interfaceKernelLawKt U β margin n A r
        ((interfaceKernelLawPatch margin A r).restrict p.2)) ∂P ≤ 2 * A.card := by
  let K := interfaceKernelLawKt U β margin n A r
  let : IsMarkovKernel K := by
    constructor
    intro b
    change IsProbabilityMeasure (interfaceKernelLawFiniteMeasure U β margin n A r b)
    unfold interfaceKernelLawFiniteMeasure
    split <;> infer_instance
  exact interfaceJointLaw_annealedTV_le_smallWindow_of_markovKernel U β θ₁ θ₂ Θ n margin A r K

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
Along a winding sequence eventually in the fixed compact positive slope
range, the encoded conditional TV against the selected patch law obeys the
annealed bound at every good radius. The two exponents are weakened to the
rates at one third of the radius to match the covariance field. The
physical radius and the selected finite-period kernel are the same as in
the source. The remaining proof inputs are the actual interacting witness
tail and eventual agreement of the selected kernel with the actual restricted site law.
-/
theorem interfaceJointLaw_annealedLocality_of_actualWitnessTail_and_restrictedKernel {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (htail : InterfaceActualInteractingWitnessTailStatement) :
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∃ Ca : ℝ, 0 < Ca ∧
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
        (∀ᶠ n : ℕ in atTop,
          ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
           (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
        ∀ (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ), interfaceKernelLawGood A r →
          ∀ (Kt : ℕ → Kernel (interfaceKernelLawPatch margin A r → InterfaceKernelLawV)
            (A → InterfaceKernelLawW)),
          (∀ n, IsMarkovKernel (Kt n)) →
          (∀ᶠ n : ℕ in atTop, ∀ (hn : 3 ≤ (n.succPNat : ℕ))
            (M : RootingVolumeTorusTiling n.succPNat (Θ n.succPNat).1 (Θ n.succPNat).2),
            let m := n.succPNat
            let enl := interfaceWitnessEnlargement U β M
            let T := A.image (fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x))
            Kt n ((interfaceKernelLawPatch margin A r).restrict (interfaceJointBaseField M)) =
              (interfaceRestrictedMeasure U β hn M enl (flatTorusProjection m (Θ m).1 (Θ m).2 0) r T).map
                (fun G => interfaceKernelLawPhysicalSites enl G A)) →
          ∀ᶠ n : ℕ in atTop,
            let law := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
            let P := (law : Measure InterfaceJointLimitConfiguration)
            letI : IsProbabilityMeasure P := law.property
            ∫ p, jointLimitTV (jointLimitConditional P A p.2)
              (Kt n ((interfaceKernelLawPatch margin A r).restrict p.2)) ∂P ≤
              Ca * A.card * (Real.exp (-(c * Real.rpow β (3 / 10) * r / 3)) +
                Real.exp (-(c * historyRadius β * r / 3))) := by
  obtain ⟨C, c, β₁, hC, hc, hβ₁, hgeom⟩ :=
    interfaceJointWindow_geometricAnnealed_le_of_actualWitnessTail U K hK htail
  obtain ⟨β₂, htransfer⟩ := interfaceJointLaw_annealedTV_le_of_kernelRestrictedComparison U
  refine ⟨c, max β₁ β₂, hc, hβ₁.trans_le (le_max_left _ _), fun β hβ => ?_⟩
  have hb₁ := (le_max_left β₁ β₂).trans hβ
  have hb₂ := (le_max_right β₁ β₂).trans hβ
  have hβpos := hβ₁.trans_le hb₁
  let a := c * Real.rpow β (3 / 10)
  let b := c * historyRadius β
  have ha : 0 ≤ a := mul_nonneg hc.le (Real.rpow_nonneg hβpos.le _)
  have hb : 0 ≤ b := mul_nonneg hc.le (by unfold historyRadius; positivity)
  let Ca := max (2 * C) (2 * Real.exp (a * 25 / 3))
  refine ⟨Ca, (by positivity : 0 < 2 * C).trans_le (le_max_left _ _), ?_⟩
  intro θ₁ θ₂ Θ hΘ margin A r hg Kt hKt hrestrict
  by_cases hr : 25 ≤ r
  · filter_upwards [hgeom β hb₁ Θ hΘ A r hr hg, hrestrict]
      with n hbound hrest
    obtain ⟨hn, hbound⟩ := hbound
    dsimp only at hbound ⊢
    let d := C * A.card * (Real.exp (-(a * r)) + Real.exp (-(b * r)))
    have hd : 0 ≤ d := by positivity
    let : IsMarkovKernel (Kt n) := hKt n
    have h := htransfer β hb₂ θ₁ θ₂ Θ n.succPNat hn margin A r d (Kt n)
      (fun M _ => hrest hn M) (by simpa only [d, a, b, neg_mul] using hbound) hd
    refine h.trans ?_
    calc
      2 * d = 2 * C * A.card * (Real.exp (-(a * r)) + Real.exp (-(b * r))) := by
        dsimp [d]
        ring
      _ ≤ Ca * A.card * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
        have hr₀ : 0 ≤ (r : ℝ) := Nat.cast_nonneg _
        have hea : Real.exp (-(a * r)) ≤ Real.exp (-(a * r / 3)) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha hr₀])
        have heb : Real.exp (-(b * r)) ≤ Real.exp (-(b * r / 3)) :=
          Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hb hr₀])
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
          (add_le_add hea heb) (by positivity) (by positivity)
  · apply Eventually.of_forall
    intro n
    dsimp only
    let : IsMarkovKernel (Kt n) := hKt n
    refine (interfaceJointLaw_annealedTV_le_smallWindow_of_markovKernel U β θ₁ θ₂ Θ n.succPNat margin A r
      (Kt n)).trans ?_
    have hr₀ : (r : ℝ) ≤ 25 := by exact_mod_cast (show r ≤ 25 by omega)
    have he : Real.exp (-(a * 25 / 3)) ≤ Real.exp (-(a * r / 3)) :=
      Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ha (sub_nonneg.mpr hr₀)])
    calc
      2 * (A.card : ℝ) =
          (2 * Real.exp (a * 25 / 3)) * A.card * Real.exp (-(a * 25 / 3)) := by
        have hinv := Real.exp_add (a * 25 / 3) (-(a * 25 / 3))
        rw [add_neg_cancel, Real.exp_zero] at hinv
        calc
          _ = 2 * A.card * (Real.exp (a * 25 / 3) * Real.exp (-(a * 25 / 3))) := by rw [← hinv, mul_one]
          _ = _ := by ring
      _ ≤ Ca * A.card * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
          (he.trans (le_add_of_nonneg_right (Real.exp_nonneg _))) (by positivity) (by positivity)

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
Along a winding sequence eventually in the fixed compact positive slope
range, the encoded conditional TV against the selected patch law obeys the
annealed bound at every good radius. The two exponents are weakened to the
rates at one third of the radius to match the covariance field. The
physical radius and the selected finite-period kernel are the same as in
the source. The remaining proof inputs are the actual interacting witness
tail and the equality of normalized site laws for same-patch realizations.
-/
theorem interfaceJointLaw_annealedLocality_of_actualWitnessTail_and_comparison {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (htail : InterfaceActualInteractingWitnessTailStatement) :
    ∃ c β₀ : ℝ, 0 < c ∧ 0 < β₀ ∧ ∀ β ≥ β₀, ∃ Ca : ℝ, 0 < Ca ∧
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
        (∀ᶠ n : ℕ in atTop,
          ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
           (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
        ∀ (margin : ℕ → ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ), interfaceKernelLawGood A r →
          (∀ b (q q' : InterfaceKernelLawRealization U β (margin r) A r b),
            interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q') →
          ∀ᶠ n : ℕ in atTop,
            let law := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
            let P := (law : Measure InterfaceJointLimitConfiguration)
            letI : IsProbabilityMeasure P := law.property
            ∫ p, jointLimitTV (jointLimitConditional P A p.2)
              (interfaceKernelLawKt U β (margin r) n.succ A r
                ((interfaceKernelLawPatch (margin r) A r).restrict p.2)) ∂P ≤
              Ca * A.card * (Real.exp (-(c * Real.rpow β (3 / 10) * r / 3)) +
                Real.exp (-(c * historyRadius β * r / 3))) := by
  obtain ⟨c, β₁, hc, hβ₁, hanneal⟩ :=
    interfaceJointLaw_annealedLocality_of_actualWitnessTail_and_restrictedKernel U K hK htail
  obtain ⟨β₂, hrestrict⟩ := interfaceJointWindowKt_eq_actualRestricted_of_comparison U
  refine ⟨c, max β₁ β₂, hc, hβ₁.trans_le (le_max_left _ _), fun β hβ => ?_⟩
  obtain ⟨Ca, hCa, hbound⟩ := hanneal β ((le_max_left _ _).trans hβ)
  refine ⟨Ca, hCa, fun θ₁ θ₂ Θ hΘ margin A r hg hcompare => ?_⟩
  let Kt (n : ℕ) := interfaceKernelLawKt U β (margin r) n.succ A r
  have hKt (n : ℕ) : IsMarkovKernel (Kt n) := by
    constructor
    intro b
    change IsProbabilityMeasure (interfaceKernelLawFiniteMeasure U β (margin r) n.succ A r b)
    unfold interfaceKernelLawFiniteMeasure
    split <;> infer_instance
  apply hbound θ₁ θ₂ Θ hΘ (margin r) A r hg Kt hKt
  filter_upwards [hrestrict β ((le_max_right _ _).trans hβ) (margin r) A r hg hcompare]
    with n hrest hn M
  exact hrest _ _ hn M

end TiltedIsing.Impl.Transfer

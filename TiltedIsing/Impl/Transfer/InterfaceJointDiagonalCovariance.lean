-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalBase
public import TiltedIsing.Impl.Interface.InterfaceConditionalLocality
public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgePhysicalSites
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeWindow
import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalSeparation

/-! # Conditional covariance of encoded interface windows -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory ProbabilityTheory Filter TiltedIsing.Impl TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped InterfaceDiscreteMeasurable ENNReal Classical

noncomputable section

/-- The annealed conditional covariance of two encoded cylinders is the image-law
average of the covariance of their geometric group observations. The translated
second window reads the black triangles at `b + g.toAdd` (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointLaw_conditionalCovariance_eq_largeBeta {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+) (n : ℕ+)
      (hn : 3 ≤ (n : ℕ)) (f h : JointLimitCylinder (ℤ × ℤ) InterfaceJointLimitSurface)
      (g : JointDiagonalShift),
      let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
      letI : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
      let h' := h.reindex (fun i => i + g.toAdd)
      let tri (x : ℤ × ℤ) := quotientHex (diagonalLattice n (Θ n).1 (Θ n).2) (blackVertex x)
      @jointLimitConditionalCovariance JointDiagonalShift (ℤ × ℤ) (ℤ × ℤ)
        InterfaceJointLimitBase InterfaceJointLimitSurface _ jointDiagonalSiteAction _ _ _ _ _
        P _ f h g =
        ∫ M, |interfaceCompleteCovariance U β hn M (interfaceWitnessEnlargement U β M)
          (f.window.image tri) (h'.window.image tri)
          (fun S => f.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M)
            S f.window))
          (fun S => h'.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M)
            S h'.window))| ∂(interfaceImageMeasure U β hn) := by
  obtain ⟨β₁, hbase⟩ := interfaceJointLaw_baseMarginal_largeBeta U
  obtain ⟨β₂, hcond⟩ := interfaceJointLaw_condDistrib_at_base_largeBeta U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ θ₁ θ₂ Θ n hn f h g
  dsimp only
  let P : Measure InterfaceJointLimitConfiguration := interfaceJointLaw U β θ₁ θ₂ Θ n
  let : IsProbabilityMeasure P := (interfaceJointLaw U β θ₁ θ₂ Θ n).property
  let μ := interfaceImageMeasure (Θ₁ := (Θ n).1) (Θ₂ := (Θ n).2) U β hn
  let h' := h.reindex (fun i => i + g.toAdd)
  let K := jointLimitSurfaceConditional P
  let obs (b : (ℤ × ℤ) → InterfaceJointLimitBase) :=
    |jointLimitCovariance (K b) f.eval h'.eval|
  have hm : Measurable obs := by
    apply continuous_abs.measurable.comp
    exact ((f.measurable_eval.mul h'.measurable_eval).stronglyMeasurable.integral_kernel
      (κ := K)).measurable.sub
        (f.measurable_eval.stronglyMeasurable.integral_kernel.measurable.mul
          h'.measurable_eval.stronglyMeasurable.integral_kernel.measurable)
  let action : MulAction JointDiagonalShift (ℤ × ℤ) := jointDiagonalSiteAction
  have hshift : (fun s : (ℤ × ℤ) → InterfaceJointLimitSurface =>
      h.eval (s ∘ fun i => @SMul.smul _ _ action.toSMul g⁻¹ i)) = h'.eval := by
    funext s
    rw [JointLimitCylinder.reindex_eval]
    congr 1
    funext i
    have hi : @SMul.smul _ _ action.toSMul g⁻¹ i = i - (g⁻¹).toAdd := rfl
    have hg : (g⁻¹).toAdd = -g.toAdd := rfl
    simp only [Function.comp_apply, hi, hg, sub_neg_eq_add]
  change (∫ p : InterfaceJointLimitConfiguration,
    |jointLimitCovariance (K p.2) f.eval (fun s => h.eval (s ∘ fun i => @SMul.smul _ _ action.toSMul g⁻¹ i))| ∂P) = _
  rw [hshift]
  change (∫ p : InterfaceJointLimitConfiguration, obs p.2 ∂P) = _
  rw [← integral_map_of_stronglyMeasurable measurable_snd hm.stronglyMeasurable,
    show P.map Prod.snd = μ.map interfaceJointBaseField from
      hbase β ((le_max_left _ _).trans hβ) θ₁ θ₂ Θ n hn,
    integral_map_of_stronglyMeasurable measurable_from_top hm.stronglyMeasurable]
  apply integral_congr_ae
  refine ae_iff_of_countable.mpr fun M hM => ?_
  have hk : K (interfaceJointBaseField M) =
      (interfaceCompleteHistoryMeasure U β hn M).map (fun X => (interfaceJointEncode U β M X).1) :=
    hcond β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ n hn M hM id measurable_id
  change |jointLimitCovariance (K (interfaceJointBaseField M)) f.eval h'.eval| = _
  rw [hk, jointLimit_covariance_map _ _ measurable_from_top _ _ f.measurable_eval
    h'.measurable_eval]
  congr 1
  unfold jointLimitCovariance interfaceCompleteCovariance
  simp only [interfaceKernelLawPhysicalSites_window_eq_encoder, JointLimitCylinder.eval,
    Function.comp_apply, Finset.restrict_def, h']

/-- The annealed geometric-group covariance estimate gives the covariance input
of the joint-limit criterion for the actual encoded law. The radius conversion
from integer square coordinates to covered triangles costs a factor of three in
the rates and a finite multiplicative factor at fixed β (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointLaw_conditionalCovariance_le_of_locality {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (hloc : InterfaceConditionalLocalityStatement
      (fun {_} U β n a b => interfaceSixClassFamily U β n a b) interfaceWitnessEnlargementFn) :
    ∃ c β₀ : ℝ, 0 < c ∧ ∀ β ≥ β₀, ∃ Cc : ℝ, 0 < Cc ∧
      ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+),
      (∀ᶠ n : ℕ in atTop,
        ((((Θ n.succPNat).1 : ℕ) : ℝ) / (n.succPNat : ℕ),
         (((Θ n.succPNat).2 : ℕ) : ℝ) / (n.succPNat : ℕ)) ∈ K) →
      ∀ (f h : JointLimitCylinder (ℤ × ℤ) InterfaceJointLimitSurface)
        (r : ℕ) (g : JointDiagonalShift),
      (∀ a ∈ f.window, ∀ b ∈ h.window, (r : ℝ) ≤ ‖a - (b + g.toAdd)‖) →
      ∀ᶠ n : ℕ in atTop,
        let law := interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat
        letI : IsProbabilityMeasure (law : Measure InterfaceJointLimitConfiguration) := law.property
        @jointLimitConditionalCovariance JointDiagonalShift (ℤ × ℤ) (ℤ × ℤ)
          InterfaceJointLimitBase InterfaceJointLimitSurface _ jointDiagonalSiteAction _ _ _ _ _
          law _ f h g ≤ Cc * f.bound * h.bound * f.window.card *
          (Real.exp (-(c * Real.rpow β (3 / 10) * r / 3)) +
            Real.exp (-(c * historyRadius β * r / 3))) := by
  obtain ⟨C, c, cw, cs, β₁, hC, hc, _, hcs, hβ₁, hloc⟩ := hloc U K hK
  obtain ⟨β₂, hcov⟩ := interfaceJointLaw_conditionalCovariance_eq_largeBeta U
  refine ⟨c, max β₁ β₂, hc, fun β hβ => ?_⟩
  have hβ1 := (le_max_left β₁ β₂).trans hβ
  have hβ2 := (le_max_right β₁ β₂).trans hβ
  have hβpos := hβ₁.trans_le hβ1
  let a := c * Real.rpow β (3 / 10)
  let b := c * historyRadius β
  have ha : 0 ≤ a := mul_nonneg hc.le (Real.rpow_nonneg hβpos.le _)
  have hb : 0 ≤ b := mul_nonneg hc.le (by unfold historyRadius; positivity)
  let D := max (Real.exp (5 * a)) (Real.exp (5 * b))
  have hD : 0 < D := (Real.exp_pos _).trans_le (le_max_left _ _)
  obtain ⟨N, hN⟩ := hloc β hβ1
  refine ⟨C * D, mul_pos hC hD, ?_⟩
  intro θ₁ θ₂ Θ hΘ f h r g hsep
  let h' := h.reindex (fun i => i + g.toAdd)
  let k := r / 3 - 4
  have hseparation := interfaceJointWindows_separated_eventually_of_norm Θ f.window h'.window r
    (by
      intro x hx y hy
      let : DecidableEq (ℤ × ℤ) := Classical.decEq _
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact hsep x hx z hz)
  obtain ⟨L, hL⟩ := exists_nat_ge ((k : ℝ) / cs)
  filter_upwards [hΘ, hseparation, eventually_ge_atTop (max 3 (max N L))] with n hslopes hsep' hn
  dsimp only
  let m := n.succPNat
  have hn3 : 3 ≤ (m : ℕ) := by
    have := (le_max_left 3 (max N L)).trans hn
    change 3 ≤ n + 1
    omega
  have hnN : N ≤ (m : ℕ) := by
    have := ((le_max_left N L).trans (le_max_right 3 _)).trans hn
    change N ≤ n + 1
    omega
  have hnL : (L : ℝ) ≤ (m : ℕ) := by
    have := ((le_max_right N L).trans (le_max_right 3 _)).trans hn
    exact_mod_cast (show L ≤ n + 1 by omega)
  have hk : (k : ℝ) ≤ cs * (m : ℕ) := by
    have hp := (div_le_iff₀ hcs).mp (hL.trans hnL)
    linarith
  let tri := fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
  let F (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) (S : InterfaceObservationOf M) :=
    f.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) S f.window)
  let G (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) (S : InterfaceObservationOf M) :=
    h'.value (interfaceKernelLawPhysicalSites (interfaceWitnessEnlargement U β M) S h'.window)
  have hbound := (hN m (Θ m).1 (Θ m).2 hnN hslopes hn3 k hk (f.window.image tri)).2.2.2
    (h'.window.image tri) hsep' F G f.bound h.bound f.bound_nonneg h.bound_nonneg
    (fun _ _ => f.bounded _) (fun _ _ => h'.bounded _)
  rw [hcov β hβ2 θ₁ θ₂ Θ m hn3 f h g]
  let J (M : RootingVolumeTorusTiling m (Θ m).1 (Θ m).2) :=
    |interfaceCompleteCovariance U β hn3 M (interfaceWitnessEnlargement U β M)
      (f.window.image tri) (h'.window.image tri) (F M) (G M)|
  change (∫ M, J M ∂(interfaceImageMeasure U β hn3)) ≤ _
  have hJ : Measurable J := measurable_from_top
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
    hJ.aestronglyMeasurable]
  have hfbound := f.bound_nonneg
  have hhbound := h.bound_nonneg
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (show 0 ≤ C * (f.window.image tri).card *
      (Real.exp (-(a * k)) + Real.exp (-(b * k))) * f.bound * h.bound by positivity)
    (show (∫⁻ M, ENNReal.ofReal (J M) ∂(interfaceImageMeasure U β hn3)) ≤ _ from by
      change (∫⁻ M, ENNReal.ofReal (J M) ∂(interfaceImageMeasure U β hn3)) ≤
        ENNReal.ofReal (C * (f.window.image tri).card *
          (Real.exp (-c * Real.rpow β (3 / 10) * k) +
            Real.exp (-c * historyRadius β * k)) * f.bound * h.bound) at hbound
      simpa only [a, b, neg_mul] using hbound)
  have hkr : (r : ℝ) ≤ 3 * (k : ℝ) + 15 := by
    exact_mod_cast (show r ≤ 3 * k + 15 by dsimp [k]; omega)
  have hexp (x : ℝ) (hx : 0 ≤ x) (hxD : Real.exp (5 * x) ≤ D) :
      Real.exp (-(x * k)) ≤ D * Real.exp (-(x * r / 3)) := by
    calc
      _ ≤ Real.exp (5 * x - x * r / 3) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hkr)]
      _ ≤ _ := by
        rw [show 5 * x - x * r / 3 = 5 * x + -(x * r / 3) by ring, Real.exp_add]
        exact mul_le_mul_of_nonneg_right hxD (Real.exp_nonneg _)
  have hsum : Real.exp (-(a * k)) + Real.exp (-(b * k)) ≤
      D * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3))) := by
    rw [mul_add]
    exact add_le_add (hexp a ha (le_max_left _ _)) (hexp b hb (le_max_right _ _))
  have hcard : ((f.window.image tri).card : ℝ) ≤ f.window.card := by
    exact_mod_cast Finset.card_image_le
  refine hreal.trans ?_
  calc
    _ ≤ C * f.window.card *
        (D * (Real.exp (-(a * r / 3)) + Real.exp (-(b * r / 3)))) * f.bound * h.bound :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hcard hC.le) hsum (by positivity)
          (by positivity)) f.bound_nonneg) h.bound_nonneg
    _ = _ := by dsimp [a, b]; ring

end

end TiltedIsing.Impl.Transfer

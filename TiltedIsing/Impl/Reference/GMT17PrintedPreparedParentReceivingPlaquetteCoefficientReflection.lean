-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCanonicalTwoLeg
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteCoefficientSum
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteLabels
import TiltedIsing.Impl.Reference.GMT17NativeChartPairingTransport
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
import Mathlib.Tactic

/-! # Reflection of the raw signed plaquette coefficients -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Reflection of a cell site while keeping its physical charge fixed. -/
@[expose] def printedPreparedPlaquetteReflectSite (α : Fin 4) (x : Position) : Position :=
  -x - (((α.val % 2 : ℕ) : ℤ), ((α.val % 2 : ℕ) : ℤ))

theorem printedPreparedPlaquetteReflectSite_involutive (α : Fin 4) :
    Function.Involutive (printedPreparedPlaquetteReflectSite α) := by
  intro x
  unfold printedPreparedPlaquetteReflectSite
  abel

private theorem reflectedCellSite (α : Fin 4) (x : Position) :
    chartCellSite α (printedPreparedPlaquetteReflectSite α x) = -chartCellSite α x := by
  obtain ⟨x₁, x₂⟩ := x
  unfold chartCellSite printedPreparedPlaquetteReflectSite chartCellDisplacement
  apply Prod.ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg] <;> ring

private theorem reflectedCellWeight (α : Fin 4) (x : Position) :
    chartCellWeight α (printedPreparedPlaquetteReflectSite α x) = chartCellWeight α x := by
  rw [chartCellWeight, reflectedCellSite, constantSiteVector, fermiPhase_neg_position]
  rfl

private def reflectPlaquette : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 3 * Equiv.swap 1 2

private theorem reflectPlaquette_offset (j : Fin 4) :
    plaquetteOffset (reflectPlaquette j) = e₁ + e₂ - plaquetteOffset j := by
  fin_cases j <;> decide

private theorem barePlaquette_reflected_value (a : ℝ) (b : Fin 4 → JetLeg)
    (x : Fin 4 → Position) :
    (printedPreparedBareTerm a .plaquette).value 4 b
      (fun j => printedPreparedPlaquetteReflectSite (b j).1 (x j)) =
        (printedPreparedBareTerm a .plaquette).value 4 b x := by
  by_cases h : ∀ j, (b j).2 = JetMultiIndex.zero
  swap
  · rw [barePlaquette_value_zero_of_jet a _ _ h, barePlaquette_value_zero_of_jet a _ _ h]
  let α (j : Fin 4) := (b j).1
  have hb : b = fun j => (α j, JetMultiIndex.zero) := funext fun j => Prod.ext rfl (h j)
  have hv (x : Fin 4 → Position) :=
    printedPreparedBareTerm_eq_translatedPermutations a .plaquette (by decide) α x
  rw [hb]
  have he (y : Fin 4 → Position) :
      (printedPreparedBareTerm a .plaquette).value 4 (fun j => (α j, JetMultiIndex.zero)) y =
        BareEndpoint.plaquette.activity a * (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          ∑' t : Position, if ∀ j, t + plaquetteOffset (σ j) = chartCellSite (α j) (y j)
            then (1 : ℂ) else 0) * ∏ j, chartCellWeight (α j) (y j) := hv y
  rw [he, he]
  simp only [reflectedCellWeight, reflectedCellSite]
  apply congrArg (fun S : ℂ => BareEndpoint.plaquette.activity a * S *
    ∏ j, chartCellWeight (α j) (x j))
  let e : Position ≃ Position := (Equiv.neg Position).trans (Equiv.addRight (-(e₁ + e₂)))
  have hs : Equiv.Perm.sign reflectPlaquette = 1 := by decide
  let A (σ : Equiv.Perm (Fin 4)) := ∑' t : Position, if ∀ j,
    t + plaquetteOffset (σ j) = chartCellSite (α j) (x j) then (1 : ℂ) else 0
  change (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
    ∑' t : Position, if ∀ j, t + plaquetteOffset (σ j) = -chartCellSite (α j) (x j)
      then (1 : ℂ) else 0) = ∑ σ, (Equiv.Perm.sign σ : ℂ) * A σ
  rw [← Equiv.sum_comp (Equiv.mulLeft reflectPlaquette)
    (fun σ : Equiv.Perm (Fin 4) => (Equiv.Perm.sign σ : ℂ) * A σ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, hs, one_mul]
  apply congrArg ((Equiv.Perm.sign σ : ℂ) * ·)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro t
  change (if ∀ j, -t + -(e₁ + e₂) + plaquetteOffset (σ j) = -chartCellSite (α j) (x j)
    then (1 : ℂ) else 0) =
    if ∀ j, t + plaquetteOffset ((reflectPlaquette * σ) j) = chartCellSite (α j) (x j)
      then 1 else 0
  congr 1
  simp only [Equiv.Perm.mul_apply, reflectPlaquette_offset]
  apply propext
  constructor <;> intro h j
  · have hj := congrArg Neg.neg (h j)
    convert hj using 1 <;> abel
  · have hj := congrArg Neg.neg (h j)
    convert hj using 1 <;> abel

private theorem topPair_reflect_zeroJet (D : InfraredShellData) (α β : Fin 4) (x y : Position)
    (hα : α.val % 2 = 0) :
    let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
    g (chartZeroJetSite α (printedPreparedPlaquetteReflectSite α x))
        (chartZeroJetSite β (printedPreparedPlaquetteReflectSite β y)) =
      -g (chartZeroJetSite α x) (chartZeroJetSite β y) := by
  intro g
  let H : Hist 0 := fun _ => (0, 0)
  have hz : ‖KernelChart.z H‖ < 1 := by change ‖(0 : ℂ)‖ < 1; simp
  have hrev (u v : Position) : g (chartZeroJetSite β v) (chartZeroJetSite α u) = 0 := by
    change jetKernelOneStepShellPairing _ (chartZeroJetSite β v) (chartZeroJetSite α u) = _
    simp [jetKernelOneStepShellPairing, chartZeroJetSite, hα]
  have hg (u v : Position) : g (chartZeroJetSite α u) (chartZeroJetSite β v) =
      chartChargeCovariance 0 0 α β (chartCellSite α u) (chartCellSite β v) := by
    have h := chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D H hz α β u v
    change g (chartZeroJetSite α u) (chartZeroJetSite β v) -
      g (chartZeroJetSite β v) (chartZeroJetSite α u) = _ at h
    have h0 : KernelChart.z H = 0 := rfl
    simpa only [hrev, sub_zero, h0] using h
  rw [hg, hg, reflectedCellSite, reflectedCellSite]
  simp only [chartChargeCovariance_eq]
  split_ifs
  · have hswap (γ : Fin 4) (u v : Position) :
        planeCovariance 0 0 (-u, γ) (-v, γ) = planeCovariance 0 0 (v, γ) (u, γ) := by
      simp only [planeCovariance, ite_true, neg_sub_neg]
    rw [hswap, planeCovariance_skew_of_norm_lt_one 0 (by simp : ‖(0 : ℂ)‖ < 1)]
    ring
  · simp

private def reflectOccurrence : (JetLeg × Position) ≃ (JetLeg × Position) :=
  (show Function.Involutive (fun v : JetLeg × Position =>
    (v.1, printedPreparedPlaquetteReflectSite v.1.1 v.2)) by
      intro v
      exact Prod.ext rfl (printedPreparedPlaquetteReflectSite_involutive v.1.1 v.2)).toPerm _

private theorem orderedCoefficient_reflect
    (D : InfraredShellData) (a : ℝ) (v : Fin 4 → JetLeg × Position)
    (h0 : (v 0).1.1.val % 2 = 0) :
    printedPreparedPlaquetteOrderedCoefficient D a (reflectOccurrence ∘ v) =
      -printedPreparedPlaquetteOrderedCoefficient D a v := by
  let K := printedPreparedBareTerm a .plaquette
  let g := ((chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))).value
  let b (j : Fin 4) := (v j).1
  let x (j : Fin 4) := (v j).2
  let y (j : Fin 4) := printedPreparedPlaquetteReflectSite (b j).1 (x j)
  change K.value 4 b y * g (b 0, y 0) (b 1, y 1) =
    -(K.value 4 b x * g (v 0) (v 1))
  rw [barePlaquette_reflected_value a b x]
  by_cases h : ∀ j, (b j).2 = JetMultiIndex.zero
  swap
  · rw [barePlaquette_value_zero_of_jet a b x h, zero_mul, zero_mul, neg_zero]
  have h0' : b 0 = ((b 0).1, JetMultiIndex.zero) := Prod.ext rfl (h 0)
  have h1' : b 1 = ((b 1).1, JetMultiIndex.zero) := Prod.ext rfl (h 1)
  have hg : g (b 0, y 0) (b 1, y 1) = -g (v 0) (v 1) := by
    change g (b 0, y 0) (b 1, y 1) = -g (b 0, x 0) (b 1, x 1)
    have H := topPair_reflect_zeroJet D (b 0).1 (b 1).1 (x 0) (x 1) h0
    change g (((b 0).1, JetMultiIndex.zero), y 0) (((b 1).1, JetMultiIndex.zero), y 1) =
      -g (((b 0).1, JetMultiIndex.zero), x 0) (((b 1).1, JetMultiIndex.zero), x 1) at H
    rw [← h0', ← h1'] at H
    exact H
  rw [hg, mul_neg]

/-- The signed sum of the actual one-pair coefficients is odd under
simultaneous inversion of the two physical retained sites. The
individual retained cell offsets include their charge displacements. -/
theorem printedPreparedPlaquette_sum_onePair_value_reflect
    (D : InfraredShellData) (a z : ℝ) (α : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    (∑ i : PrintedPreparedPlaquetteOnePair,
      (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
        (1 + (z : ℂ))).value 2 α (fun j => printedPreparedPlaquetteReflectSite (α j).1 (x j))) =
      -(∑ i : PrintedPreparedPlaquetteOnePair,
        (((printedPreparedTopOutput D a).term (.inr (.inl (i.val, .plaquette)))).normalize
          (1 + (z : ℂ))).value 2 α x) := by
  simp_rw [printedPreparedPlaquette_sum_onePair_value D a z]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [← mul_neg, ← tsum_neg]
  apply congrArg ((Equiv.Perm.sign π : ℂ) * ·)
  let e := Equiv.arrowCongr (Equiv.refl (Fin 2)) reflectOccurrence
  rw [← e.tsum_eq]
  apply tsum_congr
  intro f
  let v : Fin 4 → JetLeg × Position := Fin.append f (fun j => (α (π j), x (π j)))
  have he : Fin.append (e f) (fun j => (α (π j),
      printedPreparedPlaquetteReflectSite (α (π j)).1 (x (π j)))) = reflectOccurrence ∘ v := by
    funext j
    fin_cases j <;> rfl
  change (if (f 0).1.1.val % 2 = 0 ∧ (f 1).1.1.val % 2 ≠ 0 then
    printedPreparedPlaquetteOrderedCoefficient D a (Fin.append (e f) (fun j => (α (π j),
      printedPreparedPlaquetteReflectSite (α (π j)).1 (x (π j))))) else 0) = _
  rw [he]
  split_ifs with h
  · exact orderedCoefficient_reflect D a v h.1
  · exact neg_zero.symm

end TiltedIsing.Impl.Reference.GMT17Printed

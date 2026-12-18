-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionSubsetHistoryReadout
public import TiltedIsing.Impl.Reference.PositionTorusSubsetMass
public import TiltedIsing.Impl.Reference.NativeSuccessorMixedPair
public import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
public import TiltedIsing.Impl.Reference.NativeSuccessorMassReadout
import TiltedIsing.Impl.Reference.NativeSuccessorTrimWords
import TiltedIsing.Impl.Reference.LabelledRetainedTranslation
import TiltedIsing.Impl.Reference.LabelledSubsetTorusPair
import Mathlib.Tactic

/-! # Receiving readout of the pretrim position torus connected rows

For one ordered tuple of incoming words, the untrimmed shared position
rows of the torus shell, one for each retained slot family, read out on a
translation-neutral receiving coordinate to the rooted normalization of
the field-divided native Gaussian cumulant (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

section

variable {r : ℕ} {f : Fin (r+1) → ℕ}

/-- The balance condition of a slot family under its canonical placement. -/
abbrev NativePositionSlotsBalanced (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Finset (Fin (f i))) : Prop :=
  firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists k)).val) .fastWhite =
    firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists k)).val) .fastBlack

/-- With even incoming degrees, a balanced slot family retains an even
number of slots. -/
theorem nativePositionSlots_even_of_balanced (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Finset (Fin (f i)))
    (hb : NativePositionSlotsBalanced β k) : Even (∑ i, (k i).card) := by
  classical
  let p := Classical.choice (centeredProjected_placement_exists k)
  let role := referenceUV_torusPlacedRole β p.val
  have hn : firstTreeRoleCount role .external = ∑ i, (k i).card := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (nativeCenteredExternalLabels β p.val p.property.1)
  have hN := Fintype.card_congr (firstTreeBalancedRoleEnum role hb)
  simp only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma] at hN
  have hSum : Even (∑ i, f i) := Finset.even_sum _ (fun i _ => hf i)
  rw [← hn]
  rw [← hN] at hSum
  have h2 : firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .fastBlack +
      firstTreeRoleCount role .external =
      2 * firstTreeRoleCount role .fastBlack + firstTreeRoleCount role .external := by ring
  rw [h2, Nat.even_add] at hSum
  exact hSum.mp (even_two_mul _)

/-- The retained subset determined by a positive balanced slot family. -/
@[expose] noncomputable def nativePositionRetainedSubsetOfSlots (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : {k : ∀ i, Finset (Fin (f i)) // 0 < ∑ i, (k i).card ∧ NativePositionSlotsBalanced β k}) :
    NativePositionRetainedSubset f β where
  slots := k.val
  positive := k.property.1
  even := nativePositionSlots_even_of_balanced hf β k.val k.property.2
  balanced := k.property.2

end

/-- For one ordered tuple of incoming words, the untrimmed shared torus
position rows of all positive balanced slot families, with root `0`, unit
input conversions and unit order factor, read out on a translation-neutral
receiving coordinate to `1/r!` times the native field-divided Gaussian
cumulant. -/
theorem selectedPositionTorusConnectedTuple_coord_eq_cumulant
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * ((packet7InitialRadius (packet7C3SelectedChart P i) / 2) * L))]
    {r m : ℕ} {f src : Fin (r+1) → ℕ} (hf : ∀ l, Even (f l))
    (β : ∀ l, Fin (f l) → Bool × Bool) (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (hDirs : ∀ l a, (dirs l a).length ≤ 2)
    (keep : Fin m → Σ l, Fin (src l))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    [∀ l, IsFiniteMeasure (U l).variation]
    (u : Finset (Fin (4*irDim (packet7InitialRadius (packet7C3SelectedChart P i)) L))) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let read := (basis _).coord u
    let Valid := {k : ∀ l, Finset (Fin (f l)) //
      0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k}
    let row (k : Valid) :=
      (nativePositionRetainedSubsetOfSlots hf β k).coefficient (nativePositionShellGeometryT D g j L)
        0 dirs keep U (fun _ => 1) 1
    let cov := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let input l := nativeSuccessorPairedJetWord c L T a (β l) (dirs l) (U l)
    read 1 = 0 →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1) →
    (∑ k : Valid, read (nativeSuccessorPairedJetWord c L T a
        (nativePositionRetainedSubsetOfSlots hf β k).colors
        ((nativePositionRetainedSubsetOfSlots hf β k).directions dirs) (row k))) =
      (r.factorial : ℂ)⁻¹ * read (phiEmbed (gaussianCovarianceJointCumulant cov
        (fun l => splitAlg (substitute (input l))))) := by
  classical
  intro D c T a read Valid row cov input h0 hNeutral
  let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
  let test (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2)) :=
    nativeOrdinaryLabelledRetainedRead c L T a read α (fun l => (ds l).map E)
  have hShift (q : ℕ) (α : Fin q → Bool × Bool) (ds : Fin q → List (Fin 2))
      (y : Fin q → ℝ × ℝ) (z : ℝ × ℝ) : test q α ds (fun l => y l + z) = test q α ds y :=
    nativeOrdinaryLabelledRetainedRead_coord_translate_of_neutral
      c L T a u hNeutral q α (fun l => (ds l).map E) y z
  let pair (k : ∀ l, Finset (Fin (f l))) :=
    nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U k
      (fun q α ds y => test q α ds (y ∘ Sum.inl))
  have hRaw : read (phiEmbed (gaussianCovarianceJointCumulant cov
      (fun l => splitAlg (substitute (input l))))) = (T : ℂ)^2 * ∑ k, pair k :=
    (nativeMixedPairedJetWords_cumulant_eq_integral c L T a β dirs U cov read).trans
      (nativeMixedLabelledRestoredCumulant_pair_eq_torusSubsetSum_of_translate
        D g j hL hf 0 β dirs keep U read h0 hShift)
  have hZero (k : {k : ∀ l, Finset (Fin (f l)) //
      ¬ (0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k)}) : pair k.val = 0 := by
    have hk := k.property
    dsimp only [pair]
    unfold nativeMixedLabelledTorusSubsetPair
    by_cases hpos : 0 < ∑ l, (k.val l).card
    · rw [dite_eq_left hpos, dite_eq_right (fun hb => hk ⟨hpos, hb⟩)]
    · rw [dite_eq_right hpos]
  have hSplit : (∑ k, pair k) = ∑ k : Valid, pair k.val := by
    rw [← Fintype.sum_subtype_add_sum_subtype
      (fun k : ∀ l, Finset (Fin (f l)) => 0 < ∑ l, (k l).card ∧ NativePositionSlotsBalanced β k)
      pair]
    rw [Finset.sum_eq_zero (fun k _ => hZero k), add_zero]
  obtain ⟨B, κ₀, _, hκ₀, hMass⟩ := selectedPositionTorusRetainedSubset_weightedMass_of_inputMass P
  have hRow (k : Valid) :
      read (nativeSuccessorPairedJetWord c L T a
        (nativePositionRetainedSubsetOfSlots hf β k).colors
        ((nativePositionRetainedSubsetOfSlots hf β k).directions dirs) (row k)) =
      (T : ℂ)^2 * ((r.factorial : ℂ)⁻¹ * pair k.val) := by
    let K := nativePositionRetainedSubsetOfSlots hf β k
    have hFin : IsFiniteMeasure (row k).variation :=
      (((hMass i g j hz hL 0 le_rfl hκ₀.le K 0 dirs hDirs hf keep (fun _ => 1) 1).1 U).1)
    obtain ⟨hm, Bd, hBd⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a read
      K.colors (fun l => (K.directions dirs l).map E)
    have hPair := selectedPositionTorusRetainedSubset_pair_eq_nativeSubsetPair P i g j hz hL K 0
      dirs hDirs hf keep (fun _ => 1) 1 U (fun q α ds y => test q α ds (y ∘ Sum.inl))
      (hm.comp (Measurable.of_eval fun _ => measurable_pi_apply _)) Bd (fun y => hBd (y ∘ Sum.inl))
    have hCoord := (coord_nativeSuccessorPairedJetWord c L T a K.colors (K.directions dirs) (row k) u).trans
      (nativeSuccessorPairedJetCoord_eq_area_mul_pinned c L T a u K.colors (K.directions dirs) (row k)
        (hShift K.degree K.colors (K.directions dirs)))
    refine hCoord.trans ?_
    congr 1
    refine hPair.trans ?_
    simp only [Finset.prod_const_one, one_pow, one_mul, mul_one]
    rfl
  simp_rw [hRow, hRaw, hSplit, ← Finset.mul_sum]
  ring

end TiltedIsing.Impl.Reference.Packet7R1

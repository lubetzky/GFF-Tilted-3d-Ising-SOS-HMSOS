-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairBranching
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkPairArity
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # The counted fixed-tuple merger step -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- At fixed arity, the outgoing two-source field diagrams have a carry
term controlled by the incoming pair at the same tuple. The new-merger
term uses only incoming singleton rows and has the shell's additional
pinning factor and connecting exponential. -/
theorem sourceRGOutgoingFixedMarkTaylorMass_branching_le_of_twoSourceMerger
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint u X Y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (hu : 0 ≤ u) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    let U := sourceRGSourceFreeInput D g H V j
    let ec := Subtype.val ∘ e
    let R := Real.exp (-(κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)))
    let θ := (Cpoint / Cint) * s
    let lam := (Cint / Cgram) / 2
    ∀ (G : ∀ b : Bool, JetKernelTreeShellControl (sourceRGPairing D g j)
      (if b then 2 * κ else κ) s Cint Cgram),
    (∀ (b : Bool) (l z : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing D g j).value l z‖ *
        jetKernelOneStepLineWeight (if b then 2 * κ else κ) s (l.2 - z.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + z.1.2.order))) →
    (∀ b : Bool, U.FiniteAt (if b then 2 * κ else κ) ρ s ∧
      (U.normAt (if b then 2 * κ else κ) ρ s).toReal ≤ u) →
    H.normalization j ≠ 0 →
    1 / Real.sqrt (2 * ‖H.normalization j‖) + 4 * (Real.sqrt Cgram / ρ) ≤ 1 →
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    let word {m : ℕ} (b : Bool) (e' : Fin m → CoefficientRgEdge) :=
      let T := coefficientRgSourceTupleSupport e'
      let eT (i : Fin m) : T := ⟨e' i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      sourceRGFixedMarkWordRow D g H V w j (if b then 2 * κ else κ) ρ eT
    (∀ (b : Bool) {m : ℕ}, m ≠ 0 → ∀ e' : Fin m → CoefficientRgEdge, Summable (word b e')) →
    (∀ σ : Equiv.Perm (Fin 2), ∑' z, word false (ec ∘ σ) z ≤ X) →
    (∀ e' : Fin 1 → CoefficientRgEdge, ∑' z, word true e' z ≤ Y) →
    ∀ r : ℕ,
      let mass (d : JetKernelOneStepColorDatum (r + 2)) :=
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e
      Summable mass ∧ (∑' d, mass d) ≤
        (lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ))) *
          ((r + 2 : ℕ) * (X * u ^ (r + 1)) +
            ((r + 2 : ℕ) : ℝ) ^ 2 / 2 * (R * θ * Y ^ 2 * u ^ r)) := by
  classical
  intro s w U ec R θ lam G hpoint hU hζ hReserve hAnalytic word hWord hPair hSingle r mass
  let I := Fin (r + 2)
  let marked (o : Fin 2 → I) := Finset.univ.image o
  let split (o : Fin 2 → I) := decide (2 ≤ (marked o).card)
  let κB (b : Bool) : ℝ := if b then 2 * κ else κ
  let B (b : Bool) (f m : ℕ) (e' : Fin m → CoefficientRgEdge) :=
    (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j (κB b) (f := f) (fun _ => True) e' z) /
      (f.factorial : ℝ)
  have hDegree (b : Bool) :=
    sourceRGFixedMarkIncomingDegree_of_summable D g H V w j (κB b) hρ (fun hm t => hWord b hm t)
  have hs := (G false).scale_pos
  have hi := (G false).line_pos
  have hg := (G false).gram_pos
  let count (o : Fin 2 → I) (i : I) := Fintype.card {k : Fin 2 // o k = i}
  let labels (o : Fin 2 → I) (i : I) := (Fintype.equivFin {k : Fin 2 // o k = i}).symm
  let incoming (o : Fin 2 → I) (i : I) (d : ℕ) :=
    (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
      (if count o i = 0 then (U.degreeNorm (κB (split o)) s d).toReal
       else B (split o) (d + 2) (count o i) (fun k => ec (labels o i k).val))
  have hz (o : Fin 2 → I) (i : I) : count o i = 0 ↔ i ∉ marked o := by
    rw [Fintype.card_eq_zero_iff]
    simp only [marked, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h ⟨k, hk⟩ => h.false ⟨k, hk⟩, fun h => ⟨fun k => h ⟨k.val, k.property⟩⟩⟩
  let ordinary (b : Bool) (d : ℕ) :=
    (s ^ 2)⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) * (U.degreeNorm (κB b) s d).toReal
  have hOrd (b : Bool) (d : ℕ) : ordinary b d = U.oneStepInputDegreeMass (κB b) ρ s (d + 2) := by
    rw [JetKernel.oneStepInputDegreeMass_add_two, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hp : s ^ (((d + 2 : ℕ) : ℝ) / 2 - 2) = (s ^ 2)⁻¹ * (Real.sqrt s) ^ (d + 2) := by
      rw [Real.rpow_sub hs, Real.rpow_two, Real.rpow_div_two_eq_sqrt _ hs.le, Real.rpow_natCast]
      ring
    push_cast at hp
    rw [hp]
    unfold ordinary
    ring
  have hOrdinary (b : Bool) : Summable (ordinary b) ∧ (∑' d, ordinary b d) ≤ u := by
    have h := (hU b).1
    refine ⟨((summable_nat_add_iff 2).mpr h.oneStepInputDegreeMass_summable).congr
      (fun d => (hOrd b d).symm), ?_⟩
    refine (tsum_congr (hOrd b)).le.trans ?_
    refine (tsum_comp_le_tsum_of_inj h.oneStepInputDegreeMass_summable
      (U.oneStepInputDegreeMass_nonneg (κB b) ρ s) (show Function.Injective (fun d : ℕ => d + 2) from
        fun _ _ h => Nat.add_right_cancel h)).trans ?_
    rw [h.tsum_oneStepInputDegreeMass]
    exact (hU b).2
  have hNonneg (o : Fin 2 → I) (i : I) (d : ℕ) : 0 ≤ incoming o i d := by
    unfold incoming
    apply mul_nonneg (by split_ifs <;> positivity)
    split_ifs
    · exact ENNReal.toReal_nonneg
    · unfold B
      exact div_nonneg (tsum_nonneg fun z => by unfold sourceRGMixedRunningFixedMarkRow; positivity)
        (by positivity)
  have hMarked (o : Fin 2 → I) (i : I) (hi : i ∈ marked o) :
      let ei (l : Fin (count o i)) := ec (labels o i l).val
      Summable (incoming o i) ∧ (∑' d, incoming o i d) = ∑' z, word (split o) ei z := by
    intro ei
    have hi' : count o i ≠ 0 := fun h => (hz o i).mp h hi
    simpa only [incoming, hi, hi', ite_true, ite_false] using (hDegree (split o)).2 hi' ei
  have hUnmarked (o : Fin 2 → I) (i : I) (hi : i ∉ marked o) :
      Summable (incoming o i) ∧ (∑' d, incoming o i d) ≤ u := by
    simpa only [incoming, hi, (hz o i).mpr hi, ite_false, ite_true, ordinary] using hOrdinary (split o)
  have hSum (o : Fin 2 → I) (i : I) : Summable (incoming o i) := by
    by_cases hi : i ∈ marked o
    · exact (hMarked o i hi).1
    · exact (hUnmarked o i hi).1
  have hκB (o : Fin 2 → I) :
      κB (split o) = if 2 ≤ (Finset.univ.image o).card then 2 * κ else κ := by
    change (if decide (2 ≤ (Finset.univ.image o).card) = true then 2 * κ else κ) = _
    simp only [decide_eq_true_eq]
  have hMass := sourceRGOutgoingFixedMarkTaylorDatumMass_branching_sum_le_of_twoSourceMerger
    Q Kf L M sites y D g H V j hκ hρ hCpoint (Cint := Cint) (Cgram := Cgram)
    (r := r + 1) (Nat.succ_pos r) (B ∘ split) e
    (fun o => by
      change JetKernelTreeShellControl _ (if 2 ≤ (Finset.univ.image o).card then 2 * κ else κ) _ _ _
      rw [← hκB o]
      exact G (split o))
    (fun o l z => by
      change ‖(sourceRGPairing D g j).value l z‖ *
        jetKernelOneStepLineWeight (if 2 ≤ (Finset.univ.image o).card then 2 * κ else κ) s (l.2 - z.2) ≤ _
      rw [← hκB o]
      exact hpoint (split o) l z)
    (fun o => by
      change U.FiniteAt (if 2 ≤ (Finset.univ.image o).card then 2 * κ else κ) ρ s
      rw [← hκB o]
      exact (hU (split o)).1)
    hAnalytic (fun o => by
      change SourceRGRunningFixedMarkBudget D g H V w j
        (if 2 ≤ (Finset.univ.image o).card then 2 * κ else κ) (B (split o))
      rw [← hκB o]
      exact (hDegree (split o)).1)
    hζ hReserve labels (fun o i => by dsimp only; rw [← hκB o]; exact hSum o i)
  refine ⟨hMass.1, hMass.2.trans ?_⟩
  let weight (o : Fin 2 → I) := ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ))
  let amp (o : Fin 2 → I) := if 2 ≤ (marked o).card then R else 1
  have hFactor : (2 / ((r + 1 + 1 : ℕ) * (r + 1 : ℕ)) * (Cint / Cgram) ^ (r + 1) *
        (1 / 2 : ℝ) ^ (r + 1 + 1)) =
      lam ^ (r + 1) / ((r + 2 : ℕ) * (r + 1 : ℕ)) := by
    unfold lam
    have h := mul_pow (Cint / Cgram) (1 / 2 : ℝ) (r + 1)
    rw [show (Cint / Cgram) / 2 = (Cint / Cgram) * (1 / 2) by ring, h,
      pow_succ (1 / 2 : ℝ) (r + 1)]
    ring
  dsimp only
  rw [hFactor]
  simp only [← hκB]
  change (_ * ∑ o, weight o * amp o * θ ^ ((marked o).card - 1) * ∏ i, ∑' d, incoming o i d) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by unfold lam; positivity)
  refine le_trans (Finset.sum_le_sum fun o _ => ?_)
    (sourceAllocation_twoSource_sum_le (k := r + 2) hu hX hY
      (show 0 ≤ θ by unfold θ; positivity) (Real.exp_nonneg _))
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  have hc₁ : 1 ≤ (marked o).card := Finset.card_pos.mpr
    ⟨o 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hc₂ : (marked o).card ≤ 2 :=
    Finset.card_image_le.trans_eq (by simp)
  have hProd (b : ℝ) (h : ∀ i ∈ marked o, (∑' d, incoming o i d) ≤ b) :
      (∏ i, ∑' d, incoming o i d) ≤ b ^ (marked o).card * u ^ (r + 2 - (marked o).card) := by
    refine (Finset.prod_le_prod₀ (fun i _ => tsum_nonneg (hNonneg o i))
      (g := fun i => if i ∈ marked o then b else u) (fun i _ => ?_)).trans_eq ?_
    · split_ifs with hi
      · exact h i hi
      · exact (hUnmarked o i hi).2
    · rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.prod_const, Finset.prod_const, ← Finset.sdiff_eq_filter]
      have hs := Finset.card_sdiff_of_subset (Finset.subset_univ (marked o))
      rw [Finset.card_univ, show Fintype.card I = r + 2 from Fintype.card_fin _] at hs
      rw [hs]
  change amp o * (θ ^ ((marked o).card - 1) * ∏ i, ∑' d, incoming o i d) ≤
    if (marked o).card = 1 then X * u ^ (r + 1) else R * (θ * (Y ^ 2 * u ^ r))
  by_cases hc : (marked o).card = 1
  · have hn : ¬ 2 ≤ (marked o).card := by omega
    have hp := hProd X fun i hi => by
      have hall : ∀ k : Fin 2, o k = i := by
        obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc
        have hei : i = l := by simpa [hl] using hi
        intro k
        have hk := Finset.mem_image_of_mem o (Finset.mem_univ k)
        have hk' : o k ∈ marked o := hk
        rw [hl, Finset.mem_singleton] at hk'
        exact hk'.trans hei.symm
      let p : {k : Fin 2 // o k = i} ≃ Fin 2 :=
        ⟨Subtype.val, fun k => ⟨k, hall k⟩, fun k => Subtype.ext rfl, fun _ => rfl⟩
      have he : count o i = 2 := (Fintype.card_congr p).trans (Fintype.card_fin 2)
      have hrow := (hMarked o i hi).2
      rw [hrow]
      change (∑' z, word (split o) (fun l => ec (labels o i l).val) z) ≤ X
      have hspl : split o = false := by simp [split, hn]
      rw [hspl]
      have hRel (n : ℕ) (hn : n = 2) (p' : Fin n ≃ Fin 2) :
          (∑' z, word false (ec ∘ p') z) ≤ X := by
        subst n
        exact hPair p'
      exact hRel _ he ((labels o i).trans p)
    rw [ite_eq_left hc, show amp o = 1 from ite_eq_right hn, hc, Nat.sub_self, pow_zero, one_mul, one_mul]
    simpa only [hc, pow_one, show r + 2 - 1 = r + 1 by omega] using hp
  · have hc' : (marked o).card = 2 := by omega
    have hc'' : 2 ≤ (marked o).card := by omega
    have hInjective : Function.Injective o := by
      have h : (Finset.univ.image o).card = (Finset.univ : Finset (Fin 2)).card := by
        simpa [marked] using hc'
      exact fun x y hxy => (Finset.card_image_iff.mp h) (Finset.mem_univ x) (Finset.mem_univ y) hxy
    have hp := hProd Y fun i hi => by
      have he : count o i = 1 := by
        have h₀ : count o i ≠ 0 := fun h => (hz o i).mp h hi
        have h₁ : count o i ≤ 1 := by
          unfold count
          rw [Fintype.card_le_one_iff_subsingleton]
          exact ⟨fun a b => Subtype.ext (hInjective (a.property.trans b.property.symm))⟩
        omega
      rw [(hMarked o i hi).2]
      change (∑' z, word (split o) (fun l => ec (labels o i l).val) z) ≤ Y
      have hspl : split o = true := by simp [split, hc'']
      rw [hspl]
      have hRel (n : ℕ) (hn : n = 1) (t : Fin n → CoefficientRgEdge) :
          (∑' z, word true t z) ≤ Y := by
        subst n
        exact hSingle t
      exact hRel _ he _
    rw [ite_eq_right hc, show amp o = R from ite_eq_left hc'', hc',
      show 2 - 1 = (1 : ℕ) by decide, pow_one]
    simpa only [hc', show r + 2 - 2 = r by omega, mul_assoc] using
      mul_le_mul_of_nonneg_left hp (show 0 ≤ R * θ by unfold R θ; positivity)

end TiltedIsing.Impl.RG

end

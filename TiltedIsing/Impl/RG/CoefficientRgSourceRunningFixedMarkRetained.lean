-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkTaylorEngineering
import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # The retained field count in the fixed-mark Taylor majorant -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- The positive Taylor mass of a single color datum, in the outgoing
fixed-mark field norm. The coefficients are summed over both internal
and retained jet coordinates and the source tuple stays fixed. -/
@[expose] noncomputable def sourceRGOutgoingFixedMarkTaylorDatumMass
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ ρ : ℝ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin m → E) : ℝ :=
  let s := infraredScale D.shell j
  let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p) (F := E) j
  let U := sourceRGSourceFreeInput D g H V j
  let G := sourceRGPairing D g j
  let prefactor := ρ ^ d.external * (s / 2) ^ ((d.external : ℝ) / 2 - 1) *
    ‖(H.normalization j)⁻¹ ^ (d.external / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖
  prefactor * ∑ h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex,
    (∑ π : Equiv.Perm (Fin d.external),
      ∑' u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) × (Fin d.external → JetLeg × (ℤ × ℤ)),
        let α := fun k => (u.2 k).1
        let x := fun k => (u.2 k).2
        s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x (Subtype.val ∘ e) *
          ‖coefficientRgSourceTaylorReadout (fun t =>
            sourceRGOutgoingWickTerm G d (fun _ => sourceRGRawAdd U.value (δ t)) α x (π, u.1, h)) e‖) /
      (d.external.factorial : ℝ)

/-- Every term of the absolute fixed-source Taylor mass is nonnegative. -/
theorem sourceRGOutgoingFixedMarkTaylorDatumMass_nonneg
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData)
    (g : SourceRGNormalizedShells) (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) {r m : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    {E : Finset CoefficientRgEdge} (e : Fin m → E) :
    0 ≤ sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ d e := by
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  unfold sourceRGOutgoingFixedMarkTaylorDatumMass
  dsimp only
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro t _
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun π _ => tsum_nonneg fun u => by
    unfold sourceRGFixedMarkOutgoingWeight
    positivity

set_option backward.isDefEq.respectTransparency false in
/-- The norm of the signed fixed-tuple Wick coefficients at a retained
profile is bounded by the corresponding majorant term. The proof
takes the retained degree and pair count from one actual Wick history,
and the fibre is zero when there is no such history. -/
theorem sourceRGOutgoingFixedMarkTaylorDatumMass_retained_sum_le_of_fixedMarkBudget
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGPairing D g j) κ
      (infraredScale D.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale D.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale D.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput D g H V j).FiniteAt κ ρ (infraredScale D.shell j))
    (hCpoint : 0 ≤ Cpoint) (B : (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {r m : ℕ} (degree : Fin (r + 1) → ℕ)
    (retained : {e // e ∈ jetKernelOneStepRetainedBox degree})
    {E : Finset CoefficientRgEdge} (rootMark : Fin m) (e : Fin m → E) :
    let s := infraredScale D.shell j
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    SourceRGRunningFixedMarkBudget D g H V w j κ B →
    H.normalization j ≠ 0 →
    let U := sourceRGSourceFreeInput D g H V j
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained.val
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained.val S b
    let ec := Subtype.val ∘ e
    let count (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin m // o k = i}
    ∀ (labels : ∀ (o : Fin m → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin m // o k = i}),
    let a := 1 / Real.sqrt (2 * ‖H.normalization j‖)
    let τ := Real.sqrt Cgram / ρ
    let marked (o : Fin m → Fin (r + 1)) := Finset.univ.image o
    let incoming (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) :=
      (if i ∈ marked o then s⁻¹ else (s ^ 2)⁻¹) *
        ρ ^ (degree i + 2) * (Real.sqrt s) ^ (degree i + 2) *
        (if count o i = 0 then (U.degreeNorm κ s (degree i)).toReal
         else B (degree i + 2) (count o i) (fun l => ec (labels o i l).val))
    (∑ S, ∑ b, sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ (datum S b) e) ≤
      (2 * (Cint / Cgram) ^ r / ((r + 1).factorial : ℝ)) *
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained.val i)) : ℝ) *
      (∏ i, ((degree i + 2).choose (retained.val i) : ℝ) * a ^ (retained.val i) *
        τ ^ (degree i + 2 - retained.val i)) *
      ∑ o : Fin m → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) *
        ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i := by
  classical
  intro s w hAnalytic hB hζ U I datum ec count labels a τ marked incoming
  have hs := G.scale_pos
  have hci := G.line_pos
  have hcg := G.gram_pos
  by_cases h : ∃ (S : I) (b : JetKernelOneStepColorFiber degree retained.val S),
      Nonempty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
        (datum S b).family.whiteVertex)
  · obtain ⟨S₀, b₀, ⟨t₀⟩⟩ := h
    let d₀ := datum S₀ b₀
    let q := d₀.pairs
    let k := d₀.external / 2
    have hEvenEq : 2 * k = d₀.external := by
      rcases d₀.external_even with ⟨l, hl⟩
      dsimp only [k]
      omega
    have hExternal (S b) : (datum S b).external = 2 * k := by
      rw [(datum S b).external_eq, hEvenEq, d₀.external_eq]
      rfl
    have hRetained : (∑ i, retained.val i) = 2 * k := by
      rw [hEvenEq, d₀.external_eq]
      rfl
    have hTotal : (∑ i, (degree i + 2)) = 2 * q + 2 * k := by
      have h := d₀.total_degree
      change (∑ i, (degree i + 2)) = q + q + d₀.external at h
      omega
    have hLe (i) : retained.val i ≤ degree i + 2 :=
      Nat.le_of_lt_succ (Finset.mem_range.mp ((Fintype.mem_piFinset.mp retained.property) i))
    have hstep {p l : ℕ} (hist : ContractionHistory p l) : l ≤ p := by
      induction l generalizing p with
      | zero => exact Nat.zero_le _
      | succ l ih =>
        cases p with
        | zero => exact hist.elim
        | succ p =>
          obtain ⟨_, _, htail⟩ := hist
          exact Nat.succ_le_succ (ih htail)
    have hTree : r ≤ q := by
      have hc := wickSpanningTrees_card t₀.1.property
      rw [Fintype.card_fin] at hc
      have ht := hstep t₀.2.val
      rw [Finset.length_toList] at ht
      change t₀.1.val.card ≤ q at ht
      omega
    have hb := (sourceRGOutgoingFixedMarkTaylorDegree_halfScale_sum_le_of_fixedMarkBudget
      Q Kf L M sites y D g H V j hρ G hpoint hU hCpoint B degree retained.val rootMark e
      hTotal hRetained hLe hTree hζ hAnalytic hB labels).2
    dsimp only at hb
    refine (le_of_eq ?_).trans hb
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    apply Finset.sum_congr rfl
    intro b _
    dsimp only [sourceRGOutgoingFixedMarkTaylorDatumMass]
    have hhalf : (datum S b).external / 2 = k := by rw [hExternal]; omega
    rw [hhalf, show (ρ ^ (datum S b).external : ℝ) = ρ ^ (2 * k) by rw [hExternal],
      show (s / 2) ^ (((datum S b).external : ℝ) / 2 - 1) =
        (s / 2) ^ (((2 * k : ℕ) : ℝ) / 2 - 1) by rw [hExternal]]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have hf (π : Equiv.Perm (Fin (datum S b).external)) :
        (∑' u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ)),
          (s ^ 2) ^ r * s ^ jetWordOrder (fun i => (u.2 i).1) *
            sourceRGFixedMarkOutgoingWeight κ s (fun i => (u.2 i).2) ec *
            ‖coefficientRgSourceTaylorReadout (fun A =>
              sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
                (fun _ => sourceRGRawAdd U.value
                  (sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
                    j A)) (fun i => (u.2 i).1) (fun i => (u.2 i).2) (π, u.1, t)) e‖) =
          (s ^ 2) ^ r * (∑' u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ)),
          s ^ jetWordOrder (fun i => (u.2 i).1) * sourceRGFixedMarkOutgoingWeight κ s (fun i => (u.2 i).2) ec *
            ‖coefficientRgSourceTaylorReadout (fun A =>
              sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
                (fun _ => sourceRGRawAdd U.value
                  (sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
                    j A)) (fun i => (u.2 i).1) (fun i => (u.2 i).2) (π, u.1, t)) e‖) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro u
      ring
    dsimp only [s, U, w, ec, datum] at hf
    simp_rw [hf, ← Finset.mul_sum]
    dsimp only [s, datum, w, U, ec]
    field_simp [show infraredScale D.shell j ≠ 0 from hs.ne']
  · have hzero (S : I) (b : JetKernelOneStepColorFiber degree retained.val S) :
        sourceRGOutgoingFixedMarkTaylorDatumMass D g H V w j κ ρ (datum S b) e = 0 := by
      have : IsEmpty (JetKernelOneStepWickHistories (datum S b).family.blackVertex
          (datum S b).family.whiteVertex) := ⟨fun t => h ⟨S, b, ⟨t⟩⟩⟩
      simp only [sourceRGOutgoingFixedMarkTaylorDatumMass, Finset.sum_of_isEmpty, mul_zero]
    simp only [hzero, Finset.sum_const_zero]
    have hi (o : Fin m → Fin (r + 1)) (i : Fin (r + 1)) : 0 ≤ incoming o i := by
      unfold incoming
      apply mul_nonneg (by split_ifs <;> positivity)
      split_ifs with hcount
      · exact ENNReal.toReal_nonneg
      · have hb := (hB (degree i + 2) (count o i) (fun l => ec (labels o i l).val)
          (by omega) hcount).2
        have hsum : 0 ≤ (∑' z, sourceRGMixedRunningFixedMarkRow D g H V w j κ
            (f := degree i + 2) (fun _ => True) (fun l => ec (labels o i l).val) z) :=
          tsum_nonneg fun z => by unfold sourceRGMixedRunningFixedMarkRow; positivity
        exact nonneg_of_mul_nonneg_right (hsum.trans hb)
          (show (0 : ℝ) < (degree i + 2).factorial by positivity)
    have hp : 0 ≤ (∑ o : Fin m → Fin (r + 1),
        ((∏ i, ((count o i).factorial : ℝ)) / (m.factorial : ℝ)) *
          ((Cpoint / Cint) * s) ^ ((marked o).card - 1) * ∏ i, incoming o i) := by
      exact Finset.sum_nonneg fun o _ => mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ => hi o i)
    exact mul_nonneg (by unfold a τ; positivity) hp

end TiltedIsing.Impl.RG

end

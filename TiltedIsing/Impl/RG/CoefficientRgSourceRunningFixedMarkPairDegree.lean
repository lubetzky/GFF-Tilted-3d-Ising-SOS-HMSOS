-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkAllocatedWeights
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkTaylorDegree
import Mathlib.Tactic

/-! # The one-child and new-merger sectors at fixed field degrees -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The retained permutation average keeps the allocation-specific
spatial weight and its scalar cost. -/
theorem sourceRGOutgoingFixedMarkWickTerms_sum_le_of_twoSourceMerger
    [LinearOrder FieldOccurrence] (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (j : ℕ) (κ : ℝ) (hκ : 0 ≤ κ) {r : ℕ} {E : Finset CoefficientRgEdge} (e : Fin 2 → E)
    (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (hAnalytic : ∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let κAlloc (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)
    let amp (o : Fin 2 → Fin (r + 1)) := if split o then Real.exp (-t) else 1
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := (sourceRGSourceFreeInput D g H V j).value
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    let alloc (o : Fin 2 → Fin (r + 1)) :=
      (∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)
    ∀ labels : ∀ (o : Fin 2 → Fin (r + 1)) i,
      Fin (count o i) ≃ {k : Fin 2 // o k = i},
    let row (o : Fin 2 → Fin (r + 1)) :=
      sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (labels o) h
    (∀ o, Summable (row o)) →
    let f (π : Equiv.Perm (Fin d.external))
        (u : (Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin d.external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) d
            (fun _ => sourceRGRawAdd U (δ t)) α x (π, u.1, h)) e‖
    (∀ π, Summable (f π)) ∧
      (∑ π, ∑' u, f π u) / (d.external.factorial : ℝ) ≤ ∑ o, alloc o * (amp o * ∑' z, row o z) := by
  classical
  intro s ec split κAlloc t amp δ U count alloc labels row hRow f
  let C := ∑ o, alloc o * (amp o * ∑' z, row o z)
  have hb (π) : Summable (f π) ∧ (∑' u, f π u) ≤ C := by
    obtain ⟨alternate, hw⟩ :=
      sourceRGOutgoingFixedMarkWickTerm_taylorMass_le_of_twoSourceMerger D g H V w j κ hκ e d π h
        (hAnalytic E)
    dsimp only at hw
    have hr (o) : sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (alternate o) h =
        row o :=
      sourceRGOutgoingFixedMarkColorRow_labels_eq_of_analytic D g H V w j (κAlloc o) d o ec
        (count o) (alternate o) (labels o) h hAnalytic
    have hAlt (o) : Summable
        (sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (alternate o) h) :=
      (hr o).symm ▸ hRow o
    obtain ⟨hf, hle⟩ := hw hAlt
    refine ⟨hf, hle.trans_eq ?_⟩
    change (∑ o, alloc o * (amp o * ∑' z,
      sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) d o ec (count o) (alternate o) h z)) = C
    simp only [hr, C]
  refine ⟨fun π => (hb π).1, (div_le_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin d.external), C := Finset.sum_le_sum fun π _ => (hb π).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      exact mul_comm _ _

/-- At fixed complete and retained degrees, the signed Taylor estimate
counts the ordinary and marked children at their assigned weight. The
spatial factor for a newly split pair is kept outside the spatial sum. -/
theorem sourceRGOutgoingFixedMarkTaylorDegree_sum_le_of_twoSourceMerger
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {ι : Type*} {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p) (j : ℕ)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    {r : ℕ} (degree retained : Fin (r + 1) → ℕ)
    (B : (Fin 2 → Fin (r + 1)) → (f m : ℕ) → (Fin m → CoefficientRgEdge) → ℝ)
    {E : Finset CoefficientRgEdge} (e : Fin 2 → E) :
    let s := infraredScale D.shell j
    let ec := Subtype.val ∘ e
    let split (o : Fin 2 → Fin (r + 1)) := 2 ≤ (Finset.univ.image o).card
    let κAlloc (o : Fin 2 → Fin (r + 1)) := if split o then 2 * κ else κ
    let t := κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter ec)
    let amp (o : Fin 2 → Fin (r + 1)) := if split o then Real.exp (-t) else 1
    ∀ (_G : ∀ o, JetKernelTreeShellControl (sourceRGPairing D g j) (κAlloc o) s Cint Cgram),
    (∀ (o : Fin 2 → Fin (r + 1)) (l b : JetLeg × (ℤ × ℤ)), ‖(sourceRGPairing D g j).value l b‖ *
        jetKernelOneStepLineWeight (κAlloc o) s (l.2 - b.2) ≤
        Cpoint * s ^ (1 + (l.1.2.order + b.1.2.order))) →
    (∀ o, (sourceRGSourceFreeInput D g H V j).FiniteAt (κAlloc o) ρ s) →
    let w := movingFirstStepBulkKernel Q Kf L M sites y
    (∀ (F : Finset CoefficientRgEdge) n α x, AnalyticAt ℂ (fun t : CoefficientRgFiniteSource F =>
      sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
        j t n α x) 0) →
    (∀ o, SourceRGRunningFixedMarkBudget D g H V w j (κAlloc o) (B o)) →
    let δ := sourceRGSourceFieldDifference D g H V (coefficientRgFirstStepSourceField w D.shell.p)
      (F := E) j
    let U := sourceRGSourceFreeInput D g H V j
    let I := JetKernelOneStepSelections (fun i => degree i + 2) retained
    let datum (S : I) (b : JetKernelOneStepColorFiber degree retained S) :=
      jetKernelOneStepDatumOfFiber (Nat.succ_pos r) degree retained S b
    let count (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) := Fintype.card {k : Fin 2 // o k = i}
    ∀ (labels : ∀ (o : Fin 2 → Fin (r + 1)) i, Fin (count o i) ≃ {k : Fin 2 // o k = i}),
    let cap (o : Fin 2 → Fin (r + 1)) (i : Fin (r + 1)) :=
      if count o i = 0 then (U.degreeNorm (κAlloc o) s (degree i)).toReal
      else B o (degree i + 2) (count o i) (fun l => ec (labels o i l).val)
    let f (S : I) (b : JetKernelOneStepColorFiber degree retained S)
        (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex)
        (π : Equiv.Perm (Fin (datum S b).external))
        (u : (Fin ((datum S b).pairs + (datum S b).pairs) → JetLeg × (ℤ × ℤ)) ×
          (Fin (datum S b).external → JetLeg × (ℤ × ℤ))) :=
      let α := fun k => (u.2 k).1
      let x := fun k => (u.2 k).2
      (s ^ 2) ^ r * s ^ jetWordOrder α * sourceRGFixedMarkOutgoingWeight κ s x ec *
        ‖coefficientRgSourceTaylorReadout (fun t =>
          sourceRGOutgoingWickTerm (sourceRGPairing D g j) (datum S b)
            (fun _ => sourceRGRawAdd U.value (δ t)) α x (π, u.1, h)) e‖
    let degrees := (Finset.univ.sum (fun i => degree i + 2) - Finset.univ.sum retained) / 2
    (∀ S b h π, Summable (f S b h π)) ∧
      (∑ S, ∑ b, ∑ h, (∑ π, ∑' u, f S b h π u) / ((datum S b).external.factorial : ℝ)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i)) : ℝ) *
        (Cgram * s) ^ (degrees - r) * (∏ i, ((degree i + 2).choose (retained i) : ℝ)) *
        ∑ o : Fin 2 → Fin (r + 1), ((∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)) *
          amp o * ((Cpoint * s ^ 3) ^ ((Finset.univ.image o).card - 1) *
            (Cint * s) ^ (r + 1 - (Finset.univ.image o).card)) * ∏ i, cap o i := by
  classical
  intro s ec split κAlloc t amp G hpoint hU w hAnalytic hB δ U I datum count labels cap f degrees
  let row (o : Fin 2 → Fin (r + 1)) (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :=
    sourceRGOutgoingFixedMarkColorRow D g H V w j (κAlloc o) (datum S b) o ec (count o) (labels o) h
  let alloc (o : Fin 2 → Fin (r + 1)) := (∏ i, ((count o i).factorial : ℝ)) / ((2 : ℕ).factorial : ℝ)
  let line (o : Fin 2 → Fin (r + 1)) :=
    (Cpoint * s ^ 3) ^ ((Finset.univ.image o).card - 1) *
      (Cint * s) ^ (r + 1 - (Finset.univ.image o).card)
  let T : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i => degree i + 2 - retained i))
  let N := ∏ i, ((degree i + 2).choose (retained i) : ℝ)
  let G₀ := (Cgram * s) ^ (degrees - r)
  have hCount (o : Fin 2 → Fin (r + 1)) :
      (∀ S b h, Summable (row o S b h)) ∧
        (∑ S, ∑ b, ∑ h, ∑' z, row o S b h z) ≤ T * (G₀ * line o) * N * ∏ i, cap o i :=
    sourceRGOutgoingFixedMarkColorRows_selection_sum_le_of_fixedMarkBudget Q Kf L M sites y
      D g H V j hρ (G o) (hpoint o) (hU o) hCpoint (B o) degree retained o (0 : Fin 2) ec (count o) (labels o)
      hAnalytic (hB o)
  have hWick (S : I) (b : JetKernelOneStepColorFiber degree retained S)
      (h : JetKernelOneStepWickHistories (datum S b).family.blackVertex (datum S b).family.whiteVertex) :
      (∀ π, Summable (f S b h π)) ∧
        (∑ π, ∑' u, f S b h π u) / ((datum S b).external.factorial : ℝ) ≤
          ∑ o, alloc o * (amp o * ∑' z, row o S b h z) :=
    sourceRGOutgoingFixedMarkWickTerms_sum_le_of_twoSourceMerger D g H V w j κ hκ e (datum S b) h
      hAnalytic labels (fun o => (hCount o).1 S b h)
  let factor (o : Fin 2 → Fin (r + 1)) := alloc o * amp o
  have hFactor (o : Fin 2 → Fin (r + 1)) : 0 ≤ factor o := by
    unfold factor
    apply mul_nonneg (by unfold alloc; positivity)
    unfold amp
    split_ifs <;> positivity
  refine ⟨fun S b h => (hWick S b h).1, ?_⟩
  calc
    _ ≤ ∑ S, ∑ b, ∑ h, ∑ o, factor o * ∑' z, row o S b h z := by
      apply Finset.sum_le_sum
      intro S _
      apply Finset.sum_le_sum
      intro b _
      apply Finset.sum_le_sum
      intro h _
      simpa only [factor, mul_assoc] using (hWick S b h).2
    _ = ∑ o, factor o * ∑ S, ∑ b, ∑ h, ∑' z, row o S b h z := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ S, ∑ b, ∑ o, ∑ h, factor o * ∑' z, row o S b h z :=
          Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ S, ∑ o, ∑ b, ∑ h, factor o * ∑' z, row o S b h z :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    _ ≤ ∑ o, factor o * (T * (G₀ * line o) * N * ∏ i, cap o i) :=
      Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hCount o).2 (hFactor o)
    _ = _ := by
      change _ = T * G₀ * N * ∑ o, alloc o * amp o * line o * ∏ i, cap o i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun o _ => by unfold factor; ring

end TiltedIsing.Impl.RG

end

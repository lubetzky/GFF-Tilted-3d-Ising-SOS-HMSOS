-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellLiftedSpatialProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftSingleWeight
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftLineFibres
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftQuotientProfiles
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftAnchorProfile
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellShiftPinnedMass

/-! # Selected shifted history masses with the sourced area factors -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => ((ℤ × ℤ) ⧸ Γ)

/-- The shifted children use their original planar masses on the quotient.
The root stays absolute, and a sourced nonroot child uses the point cost
on its parent displacement fibre. -/
theorem sourcedLiftedHistoryMass_sum_le_of_shiftedQuotientProfiles
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (κ s P B : ℝ) (hs : 0 < s) (hP : 0 ≤ P) (hB : 0 ≤ B) (hroot : m root ≠ 0)
    (hPoint : ∀ l m u, (∑' z : {z : ℤ × ℤ // (z : Q[Γ]) = u},
      ‖g (l, z.val) (m, 0)‖ * jetKernelOneStepLineWeight κ s z.val) ≤ P)
    (hSum : ∀ l m, Summable (fun z => ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hLine : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (N : Fin (r + 1) → ℝ) :
    let X := ℤ × ℤ
    let Y i := {y : Fin (a.words i).length → JetLeg × X // (y (pivot i)).2 = 0}
    let A (i : Fin (r + 1)) (y : Y i) (t : X) := (s ^ 2)⁻¹ *
      Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    ∀ (bulk : (i : Fin (r + 1)) → Y i → ℝ),
    (∀ i, m i = 0 → HasSum (bulk i) (N i)) →
    (∀ i, m i = 0 → ∀ y t, A i y t ≤ bulk i y) →
    (∀ i, m i ≠ 0 → HasSum (fun p : Y i × X => A i p.1 p.2) (N i)) →
    let pins := Finset.univ.filter (fun i : {i : Fin (r + 1) // i ≠ root} => m i.val ≠ 0)
    let W := (∏ _ ∈ pins, s ^ 2 * P) * ∏ _ : {i : {i : Fin (r + 1) // i ≠ root} // i ∉ pins}, B
    let F (z : Fin (q + q + n) → JetLeg × X) :=
      ∑ h, sourcedLiftedHistoryMass a h g (sourcedShiftInput Γ a root e K κ s) sourcedNoSources κ s z
    Summable F ∧ (∑' z, F z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun v =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        ((∏ i, N i) * W) := by
  intro X Y A bulk hbulk hdom hAbs pins W F
  let π := QuotientAddGroup.mk' Γ
  let profile (i : Fin (r + 1)) (y : Y i) (u : Q[Γ]) :=
    if m i = 0 then bulk i y else ∑' t : {t : X // π t = u}, A i y t.val
  have hA (i y t) : 0 ≤ A i y t := by dsimp only [A]; positivity
  have hProfile (i y u) : 0 ≤ profile i y u := by
    by_cases hi : m i = 0
    · simpa only [profile, ite_eq_left hi] using (hA i y 0).trans (hdom i hi y 0)
    · simp only [profile, ite_eq_right hi]
      exact tsum_nonneg fun t => hA i y t.val
  have hFiber (i) (hi : m i ≠ 0) :
      HasSum (fun p : Y i × Q[Γ] => profile i p.1 p.2) (N i) := by
    simpa only [profile, ite_eq_right hi] using
      sourcedAnchorProfile_hasSum_quotient π (A i) (hA i) (hAbs i hi)
  have hRootFiber (y : Y root) (u : Q[Γ]) :
      (∑' t : {t : X // π t = u}, A root y t.val) = profile root y u := by
    simp only [profile, ite_eq_right hroot]
  have hShift (i : {i : Fin (r + 1) // i ≠ root}) (y : Y i.val) (t : X) :
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
        (s * planarTupleDiameter (Sum.elim (sourcedNoSources i.val) (fun j => (y.val j).2 + t)))) *
        ‖sourcedShiftInput Γ a root e K κ s i.val (fun j => (y.val j).1)
          (fun j => (y.val j).2 + t)‖ ≤ profile i.val y (π t) := by
    rw [mul_assoc]
    by_cases hi : m i.val = 0
    · rw [sourcedShiftInput_weighted_norm_of_trivial Γ a root e K κ s i.val (Or.inr hi)]
      simpa only [A, mul_assoc, profile, ite_eq_left hi] using hdom i.val hi y t
    · rw [sourcedShiftInput_weighted_norm_eq_quotientFiber Γ a root e K κ s i.val i.property hi]
      simp only [profile, ite_eq_right hi, A, mul_assoc, tsum_mul_left]
      exact le_rfl
  have hNm (i : Fin (r + 1)) : 0 ≤ N i := by
    by_cases hi : m i = 0
    · rw [← (hbulk i hi).tsum_eq]
      exact tsum_nonneg fun y => (hA i y 0).trans (hdom i hi y 0)
    · rw [← (hAbs i hi).tsum_eq]
      exact tsum_nonneg fun p => hA i p.1 p.2
  let eq := sourcedSpatialEquiv (L := JetLeg) (X := X) a root pivot
  let shifted := sourcedShiftInput Γ a root e K κ s
  let mass (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (u : _) :=
    sourcedLiftedHistoryMass a h g shifted sourcedNoSources κ s (eq.symm u)
  have hW : 0 ≤ W := mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity)
    (Finset.prod_nonneg fun _ _ => hB)
  have hSpatial (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (mass h) ∧ (∑' u, mass h u) ≤ (∏ i, N i) * W := by
    let graph := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    let hc := (wickSpanningTrees_isTree h.1.property).connected
    let row := jetKernelOneStepParentRow a g κ s root pivot h
    have hrow y i t : 0 ≤ row y i t := by
      dsimp only [row, jetKernelOneStepParentRow, jetKernelOneStepLineWeight]
      positivity
    have hrows y i := jetKernelOneStepParentRow_summable a g hg κ s
      (B / s ^ 2) hSum hLine root pivot h y i
    have hrowB y i : (∑' t, row y i t) ≤ B := by
      refine (hrows y i).2.trans_eq ?_
      field_simp
    have hpoint y i u := jetKernelOneStepParentRow_fiber_tsum_le a g hg κ s P Γ hPoint root pivot h y i u
    have hb (i : {i : Fin (r + 1) // i ≠ root}) (hi : i ∉ pins) : m i.val = 0 := by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    have hp (i : pins) : m i.val.val ≠ 0 := (Finset.mem_filter.mp i.property).2
    have hRoot := hFiber root hroot
    have hMajor := sourcedGraphSpatialTsum_le_of_pinnedQuotientProfiles (Y := Y) π graph hc root pins
      profile hProfile (A root) (hA root) hRootFiber (hAbs root hroot).summable.prod_factor
      bulk N (fun i hi _ _ => by simp only [profile, ite_eq_left (hb i hi), le_rfl])
      (fun i hi => (hbulk i.val (hb i hi)).summable)
      (fun i => (hFiber i.val.val (hp i)).summable) hRoot.summable
      (fun i hi => (hbulk i.val (hb i hi)).tsum_eq.le)
      (fun i => (hFiber i.val.val (hp i)).tsum_eq.le) hRoot.tsum_eq.le
      row (fun _ => s ^ 2 * P) (fun _ => B) (fun _ => by positivity) (fun _ => hB)
      hrow (fun y i => (hrows y i).1) (fun y i _ u => hpoint y i u)
      (fun y i _ => ((hrows y i).1.hasSum.tsum_fiberwise π).tsum_eq.trans_le (hrowB y i))
    let U := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := X) a pivot
    let Z := {x : Fin (r + 1) → X // x root = 0}
    let reindex : (U × Z) × X ≃ (U × X) × Z :=
      { toFun := fun ((y, x), t) => ((y, t), x)
        invFun := fun ((y, t), x) => ((y, x), t)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let major (u : (U × X) × Z) := A root (u.1.1 root) u.1.2 *
      ((∏ i : {i : Fin (r + 1) // i ≠ root}, profile i.val (u.1.1 i.val) (π (u.2.val i.val) + π u.1.2)) *
        ∏ i, row u.1.1 i (u.2.val i.val - u.2.val (renormalizedAnchorParent graph hc root i)))
    have hMajor' : Summable major ∧ (∑' u, major u) ≤ (∏ i, N i) * W := by
      convert hMajor using 1 <;> congr!
    have hBound (u : (U × Z) × X) : mass h u ≤ major (reindex u) := by
      obtain ⟨⟨y, x⟩, t⟩ := u
      let M i := (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt
        (s * planarTupleDiameter (Sum.elim (sourcedNoSources i) (fun j => ((y i).val j).2 + (x.val i + t))))) *
        ‖shifted i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2 + (x.val i + t))‖
      let L := ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent graph hc root i))
      have hSource : M root = A root (y root) t := by
        simp only [M, x.property, zero_add, mul_assoc, shifted,
          sourcedShiftInput_weighted_norm_of_trivial Γ a root e K κ s root (Or.inl rfl), A]
      have hProd : (∏ i, M i) ≤ A root (y root) t *
          ∏ i : {i : Fin (r + 1) // i ≠ root}, profile i.val (y i.val) (π (x.val i.val) + π t) := by
        have he : (∏ i : {i : Fin (r + 1) // i ≠ root}, M i.val) =
            ∏ i ∈ Finset.univ.erase root, M i := (Finset.prod_subtype _ (fun i => by simp) M).symm
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root), ← he, hSource]
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => by dsimp only [M]; positivity)
          (fun i _ => ?_)) (hA root (y root) t)
        rw [← map_add]
        exact hShift i (y i.val) (x.val i.val + t)
      change sourcedLiftedHistoryMass a h g shifted sourcedNoSources κ s (eq.symm ((y, x), t)) ≤ _
      rw [sourcedLiftedHistoryMass_eq_spatialProduct a root pivot g hg shifted sourcedNoSources κ s h y x t]
      change (∏ i, M i) * L ≤ A root (y root) t *
        ((∏ i : {i : Fin (r + 1) // i ≠ root}, profile i.val (y i.val) (π (x.val i.val) + π t)) * L)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hProd (Finset.prod_nonneg fun i _ => hrow y i _)
    have hMajorSum := (reindex.summable_iff (f := major)).mpr hMajor'.1
    have hMassSum := hMajorSum.of_nonneg_of_le (fun u => by
      dsimp only [mass, sourcedLiftedHistoryMass]
      exact mul_nonneg
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun i _ => by positivity))
        (mul_nonneg (norm_nonneg _) (by
          unfold jetKernelOneStepHistoryLineWeight
          exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by
            unfold jetKernelOneStepLineWeight
            positivity)))) hBound
    refine ⟨hMassSum, (hMassSum.tsum_le_tsum hBound hMajorSum).trans ?_⟩
    exact (reindex.tsum_eq major).le.trans hMajor'.2
  have hCount := jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex mass
    _ (mul_nonneg (Finset.prod_nonneg (fun i _ => hNm i)) hW)
    (fun h => (hSpatial h).1) (fun h => (hSpatial h).2)
  have he : (fun u => ∑ h, mass h u) = F ∘ eq.symm := rfl
  rw [he] at hCount
  refine ⟨eq.symm.summable_iff.mp hCount.1, ?_⟩
  rw [← eq.symm.tsum_eq]
  exact hCount.2

end TiltedIsing.Impl.RG

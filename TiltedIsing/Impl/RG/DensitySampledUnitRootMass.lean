-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySampledUnitOrders
public import TiltedIsing.Impl.RG.DensityPhysicalUnitMemory
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceInitialEnvelope

import TiltedIsing.Impl.RG.DensityOuterBranchingMass
import TiltedIsing.Impl.RG.DensityPositiveLagLocal

import all TiltedIsing.Impl.RG.DensityInitialContractions
import all TiltedIsing.Impl.RG.DensityPhysicalUnitContact
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceSelfLocalAction

/-! # Absolute root mass for the sampled density read -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The disc mass of the incoming marked kernel controls the joint
position and root sum of the diagonal read. Branching uses the full
sum over marked placements with the original arity factorial. -/
theorem Item5PrimitivePrefix.bilinearRead_roots_summable_of_discMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ)
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl (X.paired j) κ s c₁ cΓ)
    (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (e : CoefficientRgEdge) (i t : Fin 2)
    (hOrd : X.sourcePrepared j [] = V.value)
    (hMarked : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [e] z.1 z.2.1 z.2.2‖) :
    Summable fun u : (Fin 2 → Pt) × OrderedFieldRoot =>
      ‖orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] u.2 2
        (fun l => ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l, JetMultiIndex.zero))
        (fun l => u.1 l + anchor e)‖ := by
  let U := X.sourcePrepared j [e]
  let a : Fin 2 → JetLeg := ![(jetBlackLabel i, JetMultiIndex.zero), (jetWhiteLabel t, JetMultiIndex.zero)]
  let shift (x : Fin 2 → Pt) : Fin 2 → Pt := fun l => x l + anchor e
  have hShift : Function.Injective shift := by
    intro x y h
    funext l
    exact add_right_cancel (congrFun h l)
  have ha : (fun l => ((![jetBlackLabel i, jetWhiteLabel t] : Fin 2 → Fin 4) l,
      JetMultiIndex.zero)) = a := by
    funext l
    fin_cases l <;> rfl
  rw [ha]
  let row (r : OrderedFieldRoot) (x : Fin 2 → Pt) :=
    ‖orderedFieldRoot (X.paired j) (X.sourcePrepared j) [e] r 2 a (shift x)‖
  have hCarry : Summable (fun x => row (.inl ()) x) := by
    exact ((sourceRGRawRows_summable_of_discMass G.kappa_nonneg hρ G.scale_pos U
      hMarked 0 a).norm.comp_injective hShift)
  have hSqrt : Real.sqrt (1 / 2 : ℝ) ≤ 11 / 15 := Real.sqrt_le_iff.mpr (by norm_num)
  have hSelfReserve : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5 := by
    linarith only [hSqrt, hReserve]
  have hSelf : Summable (fun z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → Pt) =>
      row (.inr (.inl z.1)) z.2) := by
    have h := sourceRGRawSelfLocalTerm_summable_of_discMass G hρ 1
      (by simpa only [inv_one, norm_one] using hSelfReserve) U i t hMarked
    let reindex (z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → Pt)) := (z.1, shift z.2)
    have hReindex : Function.Injective reindex := by
      intro x y h
      change (x.1, shift x.2) = (y.1, shift y.2) at h
      injection h with hRoot hPos
      exact Prod.ext hRoot (hShift hPos)
    refine (h.comp_injective hReindex).congr fun z => ?_
    change ‖1⁻¹ * _‖ = row (.inr (.inl z.1)) z.2
    rw [inv_one, one_mul]
    rfl
  obtain ⟨hCount, _⟩ := sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
    (by simpa only [inv_one, norm_one] using hReserve) V hV hSmall U i t hMarked
  obtain ⟨hCanonical, _⟩ :=
    sourceRGRawCanonicalLocalTerm_summable_of_countedMass (X.paired j) 1 V.value U i t hCount
  let B := (Σ k : ℕ, JetKernelOneStepColorDatum (k + 2)) × (Fin 2 → Pt)
  let term (z : B) (v : Fin (z.1.1 + 2)) :=
    sourceRGRawCanonicalLocalTerm (X.paired j) 1 V.value U i t (⟨z.1.1, z.1.2, v⟩, shift z.2)
  let pack (z : Σ z : B, Fin (z.1.1 + 2)) :
      (Σ k : ℕ, Σ _ : JetKernelOneStepColorDatum (k + 2), Fin (k + 2)) × (Fin 2 → Pt) :=
    (⟨z.1.1.1, z.1.1.2, z.2⟩, shift z.1.2)
  have hPack : Function.Injective pack := by
    rintro ⟨⟨⟨k, d⟩, x⟩, v⟩ ⟨⟨⟨l, f⟩, y⟩, w⟩ h
    have hkl : k = l := congrArg (fun z => z.1.1) h
    subst l
    have hSlots : (⟨d, v⟩ : Σ _ : JetKernelOneStepColorDatum (k + 2), Fin (k + 2)) = ⟨f, w⟩ :=
      eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
    have hdf : d = f := congrArg Sigma.fst hSlots
    subst f
    have hvw : v = w := eq_of_heq (Sigma.mk.inj hSlots).2
    have hxy : x = y := hShift (congrArg Prod.snd h)
    subst w
    subst y
    rfl
  have hSlot : Summable (fun z : Σ z : B, Fin (z.1.1 + 2) => ‖term z.1 z.2‖) :=
    hCanonical.comp_injective hPack
  have hBranch : Summable (fun z : B => row (.inr (.inr z.1)) z.2) := by
    have hTotal := ((summable_sigma_of_nonneg fun z : Σ z : B, Fin (z.1.1 + 2) =>
      norm_nonneg (term z.1 z.2)).mp hSlot).2
    simp only [tsum_fintype] at hTotal
    refine hTotal.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    have hEq : row (.inr (.inr z.1)) z.2 = ‖∑ v, term z v‖ := by
      simp only [row, orderedFieldRoot, allocate_singleton_eq_sum_update, hOrd, term,
        sourceRGRawCanonicalLocalTerm, inv_one, one_mul, Finset.mul_sum, U, a]
    rw [hEq]
    exact norm_sum_le _ _
  let split := (Equiv.sumProdDistrib Unit
    (JetKernelOneStepCanonicalSelfIndex ⊕ (Σ k : ℕ, JetKernelOneStepColorDatum (k + 2)))
    (Fin 2 → Pt)).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumProdDistrib _ _ _))
  let combined := Sum.elim
    (fun z : Unit × (Fin 2 → Pt) => row (.inl z.1) z.2)
    (Sum.elim (fun z : JetKernelOneStepCanonicalSelfIndex × (Fin 2 → Pt) =>
      row (.inr (.inl z.1)) z.2) (fun z : B => row (.inr (.inr z.1)) z.2))
  have hCarryProd : Summable (fun z : Unit × (Fin 2 → Pt) => row (.inl z.1) z.2) :=
    hCarry.comp_injective (fun x y h => Prod.ext (Subsingleton.elim x.1 y.1) h)
  have hCases : Summable combined := Summable.sum combined hCarryProd
    (Summable.sum _ hSelf hBranch)
  exact (hCases.comp_injective (split.injective.comp (Equiv.prodComm _ _).injective)).congr
    (by rintro ⟨x, _ | d | b⟩ <;> rfl)

/-- The sampled positive-lag unit is the full signed order series in
outgoing field units. The Taylor trim removes the incoming carry. -/
theorem Item5PrimitivePrefix.unitMatrix_hasSum_diagonalOrders_of_discMass_of_lt
    {D : KernelChart} (B : Item5PrimitivePrefix D) {k j : ℕ} (hk : k < j)
    (e : CoefficientRgEdge) (i : Fin 2)
    {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl ((B.withUnitSource k e i i).paired j) κ s c₁ cΓ)
    (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2) :
    let X := B.withUnitSource k e i i
    X.sourcePrepared j [] = V.value →
    (Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [e] z.1 z.2.1 z.2.2‖) →
    HasSum (fun n => X.diagonalOrdinaryOrder j e i n / (1 + B.outgoing j))
      (B.unitMatrix j k e (i, i) (i, i)) := by
  intro X hOrd hMarked
  have hRoots := X.bilinearRead_roots_summable_of_discMass j G hρ hReserve V hV hSmall e i i
    hOrd hMarked
  have hOrder := X.bilinearRead_hasSum_diagonalOrdinaryOrder_of_summable j e i hRoots
  have hCarry : X.sourceCarry j e i i = 0 := by
    rw [B.withUnitSource_sourceCarry]
    simp [ne_of_gt hk]
  change HasSum _ ((X.bilinearRead j e i i - X.sourceCarry j e i i) / (1 + B.outgoing j))
  rw [hCarry, sub_zero]
  exact hOrder.div_const _

/-- At birth the marked disc mass comes from the local unit itself.
Subtracting the carry leaves the signed positive ordinary orders. -/
theorem Item5PrimitivePrefix.unitMatrix_birth_hasSum_diagonalPositiveOrders_of_ordinaryMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (j : ℕ) (e : CoefficientRgEdge) (i : Fin 2)
    {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl ((B.withUnitSource j e i i).paired j) κ s c₁ cΓ)
    (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2) :
    let X := B.withUnitSource j e i i
    B.sourcePrepared j [] = V.value →
    HasSum (fun n => X.diagonalOrdinaryOrder j e i (n + 1) / (1 + B.outgoing j))
      (B.unitMatrix j j e (i, i) (i, i)) := by
  classical
  intro X hOrd
  have hMarked : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖X.sourcePrepared j [e] z.1 z.2.1 z.2.2‖ := by
    rw [show X.sourcePrepared j [e] = _ from B.withUnitSource_sourcePrepared_birth hz j e i i]
    exact sourceLocal_discMass_summable e _ κ ρ s
  have hRoots := X.bilinearRead_roots_summable_of_discMass j G hρ hReserve V hV hSmall e i i
    ((B.withUnitSource_sourcePrepared_nil j j e i i).trans hOrd) hMarked
  exact B.unitMatrix_self_hasSum_diagonalPositiveOrders_of_hasSum hz j e i
    (X.bilinearRead_hasSum_diagonalOrdinaryOrder_of_summable j e i hRoots)

end TiltedIsing.Impl.RG.Packet3

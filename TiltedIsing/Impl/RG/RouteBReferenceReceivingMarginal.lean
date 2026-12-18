-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceUntrimmedMarginal
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferBilinear
public import TiltedIsing.Impl.RG.RouteBReferenceSuccessorRootSum
import TiltedIsing.Impl.RG.DensityPositiveLagLocal
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceProjected
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingPairing
import Mathlib.Tactic

/-! # Receiving tests of the restored singleton marginal -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem originBilinear_summable_of_discMass
    (U : Raw) (e : Fin 3) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hDisc : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (a : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) :
    Summable fun x => ‖bilinear (0,e) U a m x‖ := by
  have hAnchor : anchor (0,e) = 0 := item5SourceAt_anchor 0 e
  have hMass := sourceBilinearMass_lt_top_of_markedDiscMass (0,e) U (κ := κ) hρ hs
    (by simpa only [hAnchor, add_zero] using hDisc)
  rw [sourceBilinearMass_eq_sum] at hMass
  have hSector : sectorMass κ s (bilinear (0,e) U a) < ⊤ :=
    (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ a)).trans_lt hMass
  exact sector_summable hs hκ _ hSector m

private theorem sourceBilinearSymbol_normalize (e : CoefficientRgEdge) (U : Raw)
    (ζ : ℂ) (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ) :
    sourceBilinearSymbol a (bilinear e (sourceRGRawNormalize ζ U) a) q =
      ζ⁻¹ * sourceBilinearSymbol a (bilinear e U a) q := by
  unfold sourceBilinearSymbol
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [bilinear, sourceRGRawNormalize, show (2 : ℕ) / 2 = 1 from rfl, pow_one,
    mul_assoc, tsum_mul_left]

/-- The receiving equality for the source-pinned tests passes to the
signed zero-transfer marginals on the same conserving bilinear test. -/
theorem routeB_zeroTransfer_receiving_symbol_eq_of_bilinear
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (J K : JetKernel D.p) (a : Fin 2 → Fin 4) (q : Fin 2 → ℝ × ℝ)
    (hq : jetQuasiMomentum a q = 0)
    (hNeutral : ∀ m : Fin 2 → JetMultiIndex, jetWordMomentum D.p (fun i => (a i,m i)) = 0)
    (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j))
    (hNextCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared (j+1))) :
    let ζ := 1 + (X.history (j+1)).2
    let L (l : SourceWord) := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt => X.sourcePrepared (j+1) [(selectedPatchFourierCoord t,e)]
      2 (fun i => (a i,m i)) x) (J.value 2 (fun i => (a i,m i)) x)) →
    (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt), HasSum (fun t : Pt => L [(selectedPatchFourierCoord t,e)] 2 (fun i => (a i,m i)) x)
      (K.value 2 (fun i => (a i,m i)) x)) →
    ∀ {κ ρ s : ℝ}, 0 ≤ κ → 0 < ρ → 0 < s →
    (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ s 0 z *
      ‖X.sourcePrepared (j+1) [(0,e)] z.1 z.2.1 z.2.2‖) →
    (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ s 0 z *
      ‖L [(0,e)] z.1 z.2.1 z.2.2‖) →
    sourceBilinearSymbol a (bilinear (0,e) (X.sourcePrepared (j+1) [(0,e)]) a) q =
      ζ⁻¹ * sourceBilinearSymbol a
        (bilinear (0,e) (orderedField (X.paired j) (X.sourcePrepared j) [(0,e)]) a) q →
    J.symbol 1 a q = K.symbol 1 a q := by
  intro ζ L hJ hK κ ρ s hκ hρ hs hDiscJ hDiscK hRead
  have hLCov : PhysicalT2SourceCovariant D.p L := by
    intro t l n β x
    have h := (hCov.orderedField (X.paired j)) t l n β x
    change ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j)
      (l.map (physicalT2ShiftEdge t)) n β (fun i => x i + t) =
      (ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j) l n β x) *
        renormalizedLatticeCharacter (jetWordMomentum D.p β) t
    rw [h, mul_assoc]
  rw [routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass _ J e hNextCov a q hq hNeutral
      (originBilinear_summable_of_discMass _ e hκ hρ hs hDiscJ a) hJ,
    routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass L K e hLCov a q hq hNeutral
      (originBilinear_summable_of_discMass _ e hκ hρ hs hDiscK a) hK]
  dsimp only [L]
  rw [sourceBilinearSymbol_normalize]
  exact hRead

/-- The zero mode of a normalized untrimmed marginal is the normalized
diagonal read of the same signed lattice output. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmed_diagonal_symbol
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3) (i : Fin 2)
    (K : JetKernel D.p) (hCov : PhysicalT2SourceCovariant D.p (X.sourcePrepared j)) :
    let ζ := 1 + (X.history (j+1)).2
    let U (l : SourceWord) := sourceRGRawNormalize ζ (orderedField (X.paired j) (X.sourcePrepared j) l)
    let a : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    ∀ {κ ρ s : ℝ}, 0 ≤ κ → 0 < ρ → 0 < s →
    (Summable fun z : HmsosSampledSourceCoefficient => hmsosSampledSourceDiscWeight κ ρ s 0 z *
      ‖U [(0,e)] z.1 z.2.1 z.2.2‖) →
    (∀ (m : Fin 2 → JetMultiIndex) (x : Fin 2 → Pt),
      HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] 2 (fun l => (a l,m l)) x)
        (K.value 2 (fun l => (a l,m l)) x)) →
    K.symbol 1 a 0 = ζ⁻¹ * X.bilinearRead j (0,e) i i := by
  intro ζ U a κ ρ s hκ hρ hs hDisc hK
  have hUCov : PhysicalT2SourceCovariant D.p U := by
    intro t l n β x
    have h := (hCov.orderedField (X.paired j)) t l n β x
    change ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j)
      (l.map (physicalT2ShiftEdge t)) n β (fun i => x i + t) =
      (ζ⁻¹^(n/2) * orderedField (X.paired j) (X.sourcePrepared j) l n β x) *
        renormalizedLatticeCharacter (jetWordMomentum D.p β) t
    rw [h, mul_assoc]
  have hFermi (m : Fin 2 → JetMultiIndex) :
      jetWordMomentum D.p (fun l => (a l,m l)) = 0 := by
    apply referenceWordMomentum_eq_zero_of_flavorNeutral
    dsimp only [a]
    fin_cases i <;> decide
  rw [routeB_zeroTransferKernel_symbol_eq_bilinearSymbol_of_mass U K e hUCov a 0
    (by simp [jetQuasiMomentum]) hFermi (originBilinear_summable_of_discMass _ e hκ hρ hs hDisc a) hK]
  dsimp only [U]
  rw [sourceBilinearSymbol_normalize]
  rfl

/-- The normalized untrimmed marginal sums the same signed roots in
every degree, including the bilinear before subtracts its local part. -/
theorem Item5PrimitivePrefix.zeroTransfer_untrimmed_value_eq_rootSum_of_rootMass
    {D : KernelChart} (X : Item5PrimitivePrefix D) (j : ℕ) (e : Fin 3)
    (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) (K : JetKernel D.p) :
    let ζ := 1 + (X.history (j+1)).2
    let row (t : Pt × OrderedFieldRoot) := orderedFieldRoot (X.paired j) (X.sourcePrepared j)
      [(selectedPatchFourierCoord t.1,e)] t.2 n a x
    Summable (fun t => ‖row t‖) →
    HasSum (fun t : Pt => sourceRGRawNormalize ζ
      (orderedField (X.paired j) (X.sourcePrepared j) [(selectedPatchFourierCoord t,e)]) n a x)
      (K.value n a x) →
    K.value n a x = ζ⁻¹^(n/2) * ∑' i : OrderedFieldRoot, ∑' t : Pt, row (t,i) := by
  intro ζ row hMass hK
  have h := routeB_orderedField_zeroTransfer_hasSum_of_rootMass (X.paired j) (X.sourcePrepared j)
    e n a x hMass
  exact hK.unique (h.mul_left (ζ⁻¹^(n/2)))

private theorem rootRows_summable_of_centeredMass
    {I : Type*} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : SourceRGRawSourceIndex → I → ℂ)
    (hT : Summable fun v : SourceRGRawSourceIndex × I =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) v.1 * ‖T v.1 v.2‖)
    (n : ℕ) (a : Fin (2*n+2) → JetLeg)
    (hContact : Summable fun r => ‖T ⟨n, a, 0⟩ r‖) :
    Summable fun z : (Fin (2*n+2) → Pt) × I => ‖T ⟨n, a, z.1⟩ z.2‖ := by
  classical
  let A := (Fin (2*n+2) → Pt) × I
  let ψ (y : Fin (2*n+2) → Pt) : ℂ := if y = 0 then 0 else 1
  have hψ (y : Fin (2*n+2) → Pt) : ‖ψ y‖ ≤ 1 := by
    by_cases h : y = 0 <;> simp [ψ, h]
  have hAway := (sourceRGRawOutgoingPairing_tsum_eq_of_weightedMass hκ hρ hs T hT n a
    ψ zero_le_one hψ (fun _ => by simp [ψ])).1
  let H (z : A) : ℝ := if z.1 = 0 then ‖T ⟨n, a, 0⟩ z.2‖ else 0
  have hH : Summable H := by
    refine (summable_prod_of_nonneg (fun z : A => by unfold H; split <;> positivity)).mpr ⟨?_, ?_⟩
    · intro y
      by_cases hy : y = 0 <;> simp [H, hy, hContact]
    · have hδ := (hasSum_ite_eq (0 : Fin (2*n+2) → Pt) (∑' r, ‖T ⟨n,a,0⟩ r‖)).summable
      refine hδ.congr fun y => ?_
      by_cases hy : y = 0 <;> simp [H, hy]
  refine (hAway.add hH).congr fun z => ?_
  by_cases hz : z.1 = 0 <;> simp [H, ψ, hz]

private theorem translatedPosition_injective {n : ℕ} {I : Type*}
    (x : Fin n → Pt) (i : Fin n) :
    Function.Injective (fun z : Pt × I => (fun l => x l - z.1, z.2)) := by
  intro z u h
  have h₁ : x i - z.1 = x i - u.1 := congrFun (congrArg Prod.fst h) i
  have h₂ := congrArg (fun w : (Fin n → Pt) × I => w.2) h
  have hneg : -z.1 = -u.1 := add_left_cancel (by simpa only [sub_eq_add_neg] using h₁)
  exact Prod.ext (neg_inj.mp hneg) h₂

/-- Centered outgoing mass and the separate coincident contact control
the joint sum of translated roots at a fixed retained coefficient. -/
theorem routeB_translatedRoots_summable_of_centeredMass
    {I : Type*} {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (T : SourceRGRawSourceIndex → I → ℂ)
    (hT : Summable fun v : SourceRGRawSourceIndex × I =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ (s/2) v.1 * ‖T v.1 v.2‖)
    (n : ℕ) (a : Fin (2*n+2) → JetLeg) (x : Fin (2*n+2) → Pt)
    (hContact : Summable fun r => ‖T ⟨n, a, 0⟩ r‖) :
    Summable fun z : Pt × I => ‖T ⟨n, a, fun l => x l - z.1⟩ z.2‖ := by
  let F (z : (Fin (2*n+2) → Pt) × I) := ‖T ⟨n, a, z.1⟩ z.2‖
  have hFull : Summable F := rootRows_summable_of_centeredMass hκ hρ hs T hT n a hContact
  change Summable (F ∘ (fun z : Pt × I => (fun l => x l - z.1, z.2)))
  exact hFull.comp_injective (translatedPosition_injective x 0)

end TiltedIsing.Impl.RG.Packet3

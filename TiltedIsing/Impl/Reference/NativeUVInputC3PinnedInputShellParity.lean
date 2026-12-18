-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputBlockSum
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopCoefficientVolume
import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputActiveBlock
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum
import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistorySlots

/-! # Odd exterior degrees in the signed native shell -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem even_retained_degree {b t : ℕ} {f : Fin b → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (κ : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack) : Even t := by
  let role := referenceUV_torusPlacedRole β κ
  obtain ⟨p, _⟩ := referencePlanar_placedHistory_externalOrder β κ hc e
  have hn : firstTreeRoleCount role .external = t := by
    simpa only [Fintype.card_fin] using Fintype.card_congr p
  have hN := Fintype.card_congr (firstTreeBalancedRoleEnum role hc)
  simp only [Fintype.card_fin, JetKernelOneStepInputSlots, Fintype.card_sigma] at hN
  have hSum : Even (∑ i, f i) := Finset.even_sum _ (fun i _ => hf i)
  obtain ⟨k, hk⟩ := hSum
  refine ⟨k - firstTreeRoleCount role .fastBlack, ?_⟩
  omega

/-- An odd exterior degree has no balanced active placement in the signed
block difference. -/
theorem nativeUVC3PinnedInputShellBlock_sub_emptyBand_eq_zero_of_odd
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (lo hi : ℤ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) (hS : S.Nonempty)
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (u : Finset (Fin (2*d))) (hu : Odd u.card) (α : Fin u.card → Bool × Bool)
    (K : let ι := (Fintype.equivFin S).symm
         NativeUVC3PinnedBlockInputs (Fintype.card S)
           (fun i => (ι i).val.2.val) (fun i => layout.sourceOrder (ι i))) :
    nativeUVC3PinnedInputShellBlock L hL M lo hi S layout u α K -
      nativeUVC3PinnedInputShellBlock L hL M hi hi S layout u α K = 0 := by
  classical
  rw [nativeUVC3PinnedInputShellBlock_sub_emptyBand L hL M lo hi S hS layout u α K]
  dsimp only
  split
  · rename_i ho
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun κ _ => ?_)
    split
    · rename_i hk
      split
      · rename_i ha
        exact ((Nat.not_even_iff_odd.mpr hu) (even_retained_degree (fun i => (ho i).2) β κ
          (referenceUV_placedSlotEquiv κ hk) ha.2.2)).elim
      · rfl
    · rfl
  · rfl

/-- The full connected increment on arbitrary common pinned children has
zero odd exterior degree. -/
theorem nativeUVC3PinnedInputShellIncrement_eq_zero_of_odd
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M h : ℕ) (K : NativeUVC3PinnedCoefficients)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (hu : Odd u.card)
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    nativeUVC3PinnedInputShellIncrement (r := r) L hL M h K χ u α j = 0 := by
  classical
  rw [nativeUVC3PinnedInputShellIncrement_eq_blockDifferences L hL M h K χ u α j (r := r)]
  dsimp only
  refine Finset.sum_eq_zero fun S _ => ?_
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hc := referenceUV_incomingBlocks_filter_card_eq_one S.val (referenceUV_incomingFamily_full S) i
  have hf : (S.val.filter (fun B => i ∈ B.1.val)).Nonempty :=
    Finset.card_pos.mp (hc.symm ▸ Nat.zero_lt_one)
  have hS : S.val.Nonempty := hf.mono (Finset.filter_subset _ _)
  rw [nativeUVC3PinnedInputShellBlock_sub_emptyBand_eq_zero_of_odd L hL (M+1)
    h (h+1 : ℕ) S.val hS _ u hu α, map_zero, smul_zero]

/-- The signed plane coefficient inherits the exact odd-degree vanishing
of every finite native torus coefficient. -/
theorem nativeUVC3TopPlaneCoefficient_eq_zero_of_odd
    {r q f : ℕ} [Nonempty (Fin (r+q))] (hf : Odd f) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hM : h ≤ M)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopPlaneCoefficient (r := r) top a h M χ α j = 0 := by
  let P := nativeUVC3TopPlaneCoefficient (r := r) top a h M χ α j
  apply (VectorMeasure.etvDist_eq_zero_iff P 0).mp
  by_contra H
  obtain ⟨L₀, Hvol⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r)
    ha le_rfl top h M hM χ α j _ (pos_iff_ne_zero.mpr H)
  let L := max 1 L₀
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  letI : Fact (0 < L) := ⟨hL⟩
  have hc := Hvol L hL (le_max_right _ _) a ⟨le_rfl, le_rfl⟩
  rw [nativeUVC3TopCoefficient_eq_zero_of_odd hf L a hL ha top h M] at hc
  exact (lt_irrefl (VectorMeasure.etvDist P 0)) hc

end TiltedIsing.Impl.Reference

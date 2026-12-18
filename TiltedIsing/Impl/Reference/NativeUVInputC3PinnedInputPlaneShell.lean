-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlaneBlock
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputTestedBlockSum
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellIncrementPlaneLimit
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # Signed plane shell identity on the actual native coefficient -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The signed difference of the two actual plane coefficients equals the
sum of the active plane-history readouts on the fixed wrapped test. -/
theorem nativeUVC3TopPlaneCoefficientDifference_wrappedPair_eq_blockSum
    {r d : ℕ} [Nonempty (Fin r)] (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) (M h : ℕ) (hM : h < M)
    (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (j : Fin u.card ⊕ Fin 0) (L₀ : ℝ) [Fact (0 < L₀)]
    (F : ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (C : ℝ) (hFb : ∀ x, ‖F x‖ ≤ C) :
    let A := referenceUV_incomingFamilies (r := r) (q := 0)
    let P l := nativeUVC3TopPlaneCoefficient (r := r) top a l M Fin.elim0 α j
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_wrappedCoefficientReanchor L₀ j (P h - P (h+1))]) =
      ∑ S ∈ A.attach, nativeUVC3PlanarShellBlockReadout a top M h S.val
        (by
          let i := Classical.choice (inferInstance : Nonempty (Fin r))
          have hc := referenceUV_incomingBlocks_filter_card_eq_one S.val
            (referenceUV_incomingFamily_full S) i
          have hf : (S.val.filter (fun B => i ∈ B.1.val)).Nonempty :=
            Finset.card_pos.mp (hc.symm ▸ Nat.zero_lt_one)
          exact hf.mono (Finset.filter_subset _ _))
        (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
        u α j L₀ F hF C hFb := by
  classical
  intro A P
  let L := referencePlanar_side
  let hL := referencePlanar_side_pos
  letI (k : ℕ) : Fact (0 < L k) := ⟨hL k⟩
  let K k := nativeUVC3PinnedTorusInputs (L k) a (hL k) ha top (h+1) M
  have hside (k : ℕ) : 1 ≤ L k := by
    change 1 ≤ (k : ℝ) + 1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds_on_interval a a 0 ha
    le_rfl le_rfl
  have hv (k : ℕ) : Continuous (nativeUVTorusPotential (L k) a (hL k) ha) :=
    (Hpot a le_rfl le_rfl (L k) (hL k) (hside k)).continuous
  have hK k r q f χ β : IsFiniteMeasure (K k r q f χ β).variation :=
    nativeUVC3PinnedTorusInputs_finite (L k) a (hL k) ha (hv k) top (h+1) M r q f χ β
  have h₁ := nativeUVC3PinnedInputShellIncrement_pair_tendsto_planeCoefficientDifference
    (r := r) a ha top M h hM Fin.elim0 u α j L₀ F hF C hFb
  have hpos (S : A) : S.val.Nonempty := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin r))
    have hc := referenceUV_incomingBlocks_filter_card_eq_one S.val (referenceUV_incomingFamily_full S) i
    have hf : (S.val.filter (fun B => i ∈ B.1.val)).Nonempty :=
      Finset.card_pos.mp (hc.symm ▸ Nat.zero_lt_one)
    exact hf.mono (Finset.filter_subset _ _)
  have h₂ := tendsto_finsetSum A.attach (fun S _ =>
    nativeUVC3PinnedInputShellBlock_pair_tendsto_plane a ha top M h (by omega) S.val (hpos S)
      (referenceUV_incomingBlockEnumeration S.val (referenceUV_incomingFamily_full S))
      u α j L₀ F hF C ((norm_nonneg _).trans (hFb 0)) hFb)
  exact tendsto_nhds_unique h₁ (h₂.congr' (.of_forall fun k =>
    (nativeUVC3PinnedInputShellIncrement_wrappedPair_eq_sum (r := r) (L k) (hL k) M h (K k)
      (hK k) Fin.elim0 u α j L₀ F hF C hFb).symm))

end TiltedIsing.Impl.Reference

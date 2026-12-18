-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowWrappedVariationLimit
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit
import TiltedIsing.Impl.RG.RouteBReferenceCompact
import TiltedIsing.Impl.Reference.NativeUVInputC3TopAnchorMass
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedPairing
import all TiltedIsing.Impl.RG.RouteBReferenceOrders
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Field permutations of the pinned Route B orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

private theorem pinnedOrder_diagonal
    {D : AdaptedInfraredCutoffData} {V : RouteBReferenceOrders} (hV : V.PinnedViaUV D)
    {f m : ℕ} (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :
    let w := packet7InitialRadius D / 2
    Tendsto (fun k : ℕ =>
      let L := referencePlanar_side k
      let hL := referencePlanar_side_pos k
      letI : Fact (0 < L) := ⟨hL⟩
      VectorMeasure.etvDist (nativeUVC3TopCoefficient L w hL (packet7C3PositionScale_pos D)
        ⟨1, by norm_num⟩ 0 k r χ α (.inl ⟨0, by omega⟩)) (V f m hf χ α r)) atTop (𝓝 0) := by
  intro w
  have hw := packet7C3PositionScale_pos D
  have hK : ({w} : Set ℝ) ⊆ Ioi 0 := singleton_subset_iff.mpr hw
  let x : ({w} : Set ℝ) := ⟨w, mem_singleton w⟩
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
  obtain ⟨_, _, F, hF, _⟩ :=
    packet8RouteBReferenceRun_on_compact_widths {w} isCompact_singleton hK 1 1 one_pos one_pos
  obtain ⟨U, A, δ, hA, hδ, hCut, hVol, _⟩ := hF f m hf χ α
  have hOuter (n : ℕ) (η : ℝ≥0∞) (hη : 0 < η) : ∀ᶠ L : Ici (1 : ℝ) in atTop,
      VectorMeasure.etvDist (U x L n) (F x f m hf χ α n) ≤ η :=
    (hVol n η hη).mono fun L hL => hL x
  have hEq : F x f m hf χ α r = V f m hf χ α r := by
    ext E hE
    have h := routeB_nativeUVOrder_viaUV_of_compactLimits D χ α o
      (U x) (F x f m hf χ α) A δ hA hδ (hCut x) hOuter t r E
    exact tendsto_nhds_unique h.2 ((hV f m hf χ α r).2 E).2
  let L (k : ℕ) : Ici (1 : ℝ) := ⟨referencePlanar_side k, by
    unfold referencePlanar_side
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)⟩
  have hL : Tendsto L atTop atTop :=
    tendsto_atTop.mpr fun v => referencePlanar_side_tendsto.eventually_ge_atTop v.val
  let C (k n : ℕ) :=
    let hL := zero_lt_one.trans_le (L k).property
    letI : Fact (0 < (L k).val) := ⟨hL⟩
    nativeUVC3TopCoefficient (L k).val w hL hw t 0 k n χ α o
  have hC : ∀ k, (∑' n, δ^n * VectorMeasure.etvDist (U x (L k) n) (C k n)) ≤
      A * (3/4 : ℝ≥0∞)^k := fun k => hCut x (L k) t k
  have hLim := coefficient_diagonal_of_geometric (fun k => U x (L k)) C
    (F x f m hf χ α r) r hδ hA hC
    (ENNReal.tendsto_nhds_zero.mpr fun η hη => hL.eventually (hOuter r η hη))
  rw [hEq] at hLim
  exact hLim

/-- A field permutation of the pinned C.3 plane orders carries the fermion
sign. Reanchoring at the first field accounts for permutations that move it. -/
theorem RouteBReferenceOrders.PinnedViaUV.fieldPermute
    {D : AdaptedInfraredCutoffData} {V : RouteBReferenceOrders} (hV : V.PinnedViaUV D)
    {f m : ℕ} (hf : 2 ≤ f) (he : Even f) (χ : Fin m → Bool)
    (α : Fin f → Bool × Bool) (r : ℕ) (hr : 0 < r + m) (π : Equiv.Perm (Fin f)) :
    let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
    let R (y : (Fin f ⊕ Fin m) → ℝ × ℝ) := y ∘ π.sumCongr (Equiv.refl (Fin m))
    V f m hf χ (α ∘ π) r =
      (π.sign : ℂ) • (V f m hf χ α r).map (referenceUV_reanchor o ∘ R) := by
  intro o R
  let : Nonempty (Fin (r+m)) := ⟨⟨0, hr⟩⟩
  let L := referencePlanar_side
  let w := packet7InitialRadius D / 2
  have hw := packet7C3PositionScale_pos D
  let t : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let C (β : Fin f → Bool × Bool) (k : ℕ) (j : Fin f ⊕ Fin m) :=
    letI : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
    nativeUVC3TopCoefficient (L k) w (referencePlanar_side_pos k) hw t 0 k r χ β j
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply _
  let U k := (π.sign : ℂ) • (C α k o).map R
  let W := (π.sign : ℂ) • (V f m hf χ α r).map R
  have hU : Tendsto (fun k => VectorMeasure.etvDist (U k) W) atTop (𝓝 0) := by
    have hSign : ‖(π.sign : ℂ)‖₊ = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (pinnedOrder_diagonal hV hf χ α r) (fun _ => zero_le) ?_
    intro k
    change (U k - W).variation univ ≤ (C α k o - V f m hf χ α r).variation univ
    rw [show U k - W = (π.sign : ℂ) • (C α k o - V f m hf χ α r).map R by
      have hm := map_sub (VectorMeasure.mapGm (M := ℂ) R) (C α k o) (V f m hf χ α r)
      change (C α k o - V f m hf χ α r).map R = _ at hm
      simp only [U, W, hm, smul_sub]
      rfl,
      VectorMeasure.variation_smul, hSign, one_smul]
    exact (VectorMeasure.variation_map_le univ).trans_eq
      (by rw [Measure.map_apply hR MeasurableSet.univ, preimage_univ])
  have hWrap (k : ℕ) :
      let : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
      referenceUV_wrappedCoefficientReanchor (L k) o (U k) = C (α ∘ π) k o := by
    let hL := referencePlanar_side_pos k
    letI : Fact (0 < L k) := ⟨hL⟩
    let j := (π.sumCongr (Equiv.refl (Fin m))).symm o
    let F := nativeUVC3TopOrderedCoefficient (r := r) (f := f) (m := m)
      (L k) hL (nativeUVTorusPotential (L k) w hL hw) t 0 k
    have hPerm : C (α ∘ π) k j = U k :=
      referenceUV_symmetrizeCoefficient_map_permute F χ α o π (Equiv.refl (Fin m))
    obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w 0 hw le_rfl
    have hOne : 1 ≤ L k := by
      unfold L referencePlanar_side
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    rw [← hPerm]
    exact (nativeUVC3TopCoefficient_wrapReanchor (L k) w hL hw t 0 k
      (hPot (L k) hL hOne).continuous he χ (α ∘ π) j o).symm
  let : IsFiniteMeasure W.variation := complexMeasure_isFiniteMeasure_variation _
  have h := finiteWindow_nativeLimit_eq_reanchor_of_wrappedCoefficient_tendsto L
    referencePlanar_side_pos referencePlanar_side_tendsto o U W (V f m hf χ (α ∘ π) r)
    hU ((pinnedOrder_diagonal hV hf χ (α ∘ π) r).congr fun k => by
      let : Fact (0 < L k) := ⟨referencePlanar_side_pos k⟩
      change VectorMeasure.etvDist (C (α ∘ π) k o) _ =
        VectorMeasure.etvDist (referenceUV_wrappedCoefficientReanchor (L k) o (U k)) _
      rw [hWrap k])
  rw [h]
  unfold W
  rw [VectorMeasure.map_smul]
  congr 1
  ext E hE
  have ho := referenceUV_reanchor_measurable (G := ℝ × ℝ) o
  rw [VectorMeasure.map_apply _ ho hE,
    VectorMeasure.map_apply _ hR (ho hE), VectorMeasure.map_apply _ (ho.comp hR) hE]
  rfl

end TiltedIsing.Impl.RG.Packet3

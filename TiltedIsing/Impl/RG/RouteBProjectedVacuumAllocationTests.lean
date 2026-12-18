-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedVacuumTestReplacement
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedVacuumForestMass
import TiltedIsing.Impl.RG.RouteBProjectedSplitAnchorExchange
import TiltedIsing.Impl.RG.RouteBProjectedPairStep
import all TiltedIsing.Impl.RG.RouteBSourceScale

/-! # The signed cancellation at a fixed two-mark vacuum allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Smearing both anchors of a fixed vacuum allocation reduces it
to the two corresponding predecessor tests, or to the one pair test
when the labels have a common owner. -/
theorem routeB_pairVacuumAllocation_smeared_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) (hU : U [] = K.value) (hV : V [] = K.value)
    (A B : Pt → ℂ) (c : Fin 2 → Fin 3) (owner : Fin 2 → Fin (r + 1))
    (hPos : ∀ W ∈ ({U,V} : Set _),
      (Summable (fun z : Pt × (Fin (d.family.words (owner 0)).length → JetLeg × Pt) =>
        ‖A z.1 * W [(z.1,c 0)] (d.family.words (owner 0)).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
      (Summable (fun z : Pt × (Fin (d.family.words (owner 1)).length → JetLeg × Pt) =>
        ‖B z.1 * W [(z.1,c 1)] (d.family.words (owner 1)).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)) ∧
      (Summable (fun z : (Pt × Pt) × (Fin (d.family.words (owner 0)).length → JetLeg × Pt) =>
        ‖(A z.1.1 * B z.1.2) * W [(z.1.1,c 0),(z.1.2,c 1)] (d.family.words (owner 0)).length
          (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖)))
    (hLeft : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words (owner 0)).length
      (routeBSmear₁ A (c 0) U) (routeBSmear₁ A (c 0) V))
    (hRight : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words (owner 1)).length
      (routeBSmear₁ B (c 1) U) (routeBSmear₁ B (c 1) V))
    (hPair : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words (owner 0)).length
      (routeBSmear₂ A B c U) (routeBSmear₂ A B c V)) :
    let g := sourceRGPairing D shells j
    let row (W : SourceWord → Raw) (z : Pt × Pt) :=
      (A z.1 * B z.2) * sourceRGVacuumContraction g (r + 1) d
        (fun i => W (subword [(z.1,c 0),(z.2,c 1)] owner i))
    (∑' z, row U z) = ∑' z, row V z := by
  classical
  intro g row
  let marked : Finset (Fin (r + 1)) := {owner 0, owner 1}
  let child (W : SourceWord → Raw) (i : Fin (r + 1)) : Raw :=
    if i = owner 0 then
      if owner 0 = owner 1 then routeBSmear₂ A B c W else routeBSmear₁ A (c 0) W
    else if i = owner 1 then routeBSmear₁ B (c 1) W else W []
  have hChildTest (i : Fin (r + 1)) (hi : i ∈ marked) :
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length (child U i) (child V i) := by
    by_cases h0 : i = owner 0
    · subst i
      by_cases he : owner 0 = owner 1
      · simpa only [child, ite_true, if_pos he] using hPair
      · simpa only [child, ite_true, if_neg he] using hLeft
    · have h1 : i = owner 1 := by
        simpa only [marked, Finset.mem_insert, Finset.mem_singleton, h0, false_or] using hi
      subst i
      simpa only [child, if_neg h0, ite_true] using hRight
  have hEq := sourceRGVacuumContraction_eq_of_markedChildren D shells j H d
    (child U) (child V) marked hs hρ
    (fun i hi => by
      have hn : i ≠ owner 0 ∧ i ≠ owner 1 := by
        simpa only [marked, Finset.mem_insert, Finset.mem_singleton, not_or] using hi
      exact ⟨K, hK, by simpa only [child, if_neg hn.1, if_neg hn.2] using hU,
        by simp only [child, if_neg hn.1, if_neg hn.2, hU, hV]⟩) hChildTest
  obtain ⟨_, ⟨G⟩⟩ := H.1
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
  let E := Fin (q + q + n) → JetLeg × Pt
  have hLen (i : Fin (r + 1)) : 2 ≤ (d.family.words i).length := by rw [d.length]; omega
  let R := Real.sqrt (cΓ * infraredScale D.shell j)
  have hMult (L : Fin (r + 1) → Raw) (b : Fin (r + 1) → ℂ) :
      sourceRGVacuumContraction g (r + 1) d (fun i => routeBRawMul (b i) (L i)) =
        (∏ i, b i) * sourceRGVacuumContraction g (r + 1) d L :=
    routeB_alternatingContraction_mul (q := q) (n := n) d.family g.value d.mask L b _ _
  have hRead (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _)) (hWOrd : W [] = K.value) :
      (∑' z, row W z) = sourceRGVacuumContraction g (r + 1) d (child W) := by
    obtain ⟨h0,h1,h2⟩ := hPos W hW
    let K₀ : Fin (r + 1) → Raw := fun _ => W []
    let L (z : Pt × Pt) (i : Fin (r + 1)) := W (subword [(z.1,c 0),(z.2,c 1)] owner i)
    by_cases he : owner 0 = owner 1
    · let V₂ (z : Pt × Pt) := routeBRawMul (A z.1 * B z.2) (W [(z.1,c 0),(z.2,c 1)])
      let input (z : Pt × Pt) := Function.update K₀ (owner 0) (V₂ z)
      have hMass := sourceRGRawCompleteMajorant_anchor_summable_of_positionMass (q := q) (n := n)
        G hs hρ d.family hLen d.mask K₀ {owner 0} (owner 0) (Finset.mem_singleton_self _) V₂
        (fun _ _ => ⟨K, hK, hWOrd⟩)
        (fun _ hm hn => (hn (Finset.mem_singleton.mp hm)).elim) h2 R (Real.sqrt_nonneg _)
      have hForest := sourceRGVacuumForestRow_joint_summable_of_completeMajorant (g := g)
        G hs d input hMass
      have hRow (z : Pt × Pt) : sourceRGVacuumContraction g (r + 1) d (input z) = row W z := by
        let b (i : Fin (r + 1)) := if i = owner 0 then A z.1 * B z.2 else 1
        have hInput : input z = fun i => routeBRawMul (b i) (L z i) := by
          funext i
          by_cases hi : i = owner 0
          · subst i
            simp only [input, Function.update_self, V₂, b, L, subword_pair_eq_owner_cases, ← he, ite_true]
          · funext n a x
            simp only [input, Function.update_of_ne hi, K₀, b, L, subword_pair_eq_owner_cases, ← he,
              if_neg hi, if_neg (Ne.symm hi), routeBRawMul, one_mul]
        rw [hInput, hMult]
        simp only [b, Finset.prod_ite_eq', Finset.mem_univ, ite_true, row, L]
      have hChild : Function.update K₀ (owner 0) (routeBSmear₂ A B c W) = child W := by
        funext i
        by_cases hi : i = owner 0
        · subst i
          simp only [Function.update_self, child, ite_true, if_pos he]
        · simp only [Function.update_of_ne hi, K₀, child, ← he, if_neg hi]
      have hSwap := sourceRGVacuumContraction_update_tsum_of_jointForestMass g d K₀ (owner 0) V₂ hForest
      exact (tsum_congr (fun z => (hRow z).symm)).trans (hSwap.symm.trans
        (congrArg (sourceRGVacuumContraction g (r + 1) d) hChild))
    · let V₀ (z : Pt) := routeBRawMul (A z) (W [(z,c 0)])
      let V₁ (z : Pt) := routeBRawMul (B z) (W [(z,c 1)])
      let input (z : Pt × Pt) := Function.update (Function.update K₀ (owner 0) (V₀ z.1)) (owner 1) (V₁ z.2)
      have hMass := sourceRGRawCompleteMajorant_splitAnchors_summable_of_positionMass (q := q) (n := n)
        G hs hρ d.family hLen d.mask K₀ (owner 0) (owner 1) he V₀ V₁
        (fun _ _ _ => ⟨K, hK, hWOrd⟩) h0 h1 R (Real.sqrt_nonneg _)
      let E₀ (z : (Pt × Pt) × E) : (Pt × E) × Pt := ((z.1.1,z.2),z.1.2)
      have hE₀ : Function.Injective E₀ := by
        intro u v h
        have hLeft := congrArg (fun z : (Pt × E) × Pt => z.1.1) h
        have hRight := congrArg (fun z : (Pt × E) × Pt => z.2) h
        have hOcc := congrArg (fun z : (Pt × E) × Pt => z.1.2) h
        exact Prod.ext (Prod.ext hLeft hRight) hOcc
      have hReindex := hMass.comp_injective (i := E₀) hE₀
      have hForest := sourceRGVacuumForestRow_joint_summable_of_completeMajorant (g := g)
        G hs d input (hReindex.congr (fun _ => rfl))
      have hRow (z : Pt × Pt) : sourceRGVacuumContraction g (r + 1) d (input z) = row W z := by
        let b (i : Fin (r + 1)) :=
          (if i = owner 0 then A z.1 else 1) * (if i = owner 1 then B z.2 else 1)
        have hInput : input z = fun i => routeBRawMul (b i) (L z i) := by
          funext i
          by_cases h0 : i = owner 0
          · subst i
            simp only [input, Function.update_of_ne he, Function.update_self, V₀, b, L,
              subword_pair_eq_owner_cases, ite_true, if_neg he, if_neg (Ne.symm he), mul_one]
          · by_cases h1 : i = owner 1
            · subst i
              simp only [input, Function.update_self, V₁, b, L, subword_pair_eq_owner_cases,
                if_neg h0, if_neg he, ite_true, one_mul]
            · funext n a x
              simp only [input, Function.update_of_ne h1, Function.update_of_ne h0, K₀, b, L,
                subword_pair_eq_owner_cases, if_neg h0, if_neg h1, if_neg (Ne.symm h0),
                if_neg (Ne.symm h1), mul_one, routeBRawMul, one_mul]
        rw [hInput, hMult]
        simp only [b, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, row, L]
      have hChild : Function.update (Function.update K₀ (owner 0)
          (routeBSmear₁ A (c 0) W)) (owner 1) (routeBSmear₁ B (c 1) W) = child W := by
        funext i
        by_cases hi : i = owner 0
        · subst i
          simp only [Function.update_of_ne he, Function.update_self, child, ite_true, if_neg he]
        · by_cases hj : i = owner 1
          · subst i
            simp only [Function.update_self, child, if_neg hi, ite_true]
          · simp only [Function.update_of_ne hi, Function.update_of_ne hj, K₀, child, if_neg hi, if_neg hj]
      have hSwap := sourceRGVacuumContraction_two_updates_tsum_of_jointForestMass g d K₀
        (owner 0) (owner 1) he V₀ V₁ hForest
      exact (tsum_congr (fun z => (hRow z).symm)).trans (hSwap.symm.trans
        (congrArg (sourceRGVacuumContraction g (r + 1) d) hChild))
  exact (hRead U (Set.mem_insert _ _) hU).trans
    (hEq.trans (hRead V (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)) hV).symm)

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedColorTestReplacement
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedContactAllocation

/-! # Testing an ordered pair allocation on the next shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Test a fixed allocation at the next shell by the pair test when the
owners coincide, and by the two singleton tests when they are distinct.
The sums are over the labelled anchors of the original allocation. -/
theorem routeB_pairAllocation_smeared_tested_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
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
    let row (W : SourceWord → Raw) (z : Pt × Pt) : Raw := fun n a x =>
      (A z.1 * B z.2) * sourceRGRawColorContraction g (r + 1) d
        (fun i => W (subword [(z.1,c 0),(z.2,c 1)] owner i)) n a x
    let F (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row W z n a x
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin d.external → JetLeg,
      Summable (fun z : (Fin d.external → Pt) × (Pt × Pt) =>
        ‖row W z.2 d.external a z.1‖)) ∧
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) d.external (F U) (F V) := by
  classical
  intro g row F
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
  have hEq := sourceRGRawColorContraction_tested_eq_of_markedChildren D shells j H d
    (child U) (child V) marked (owner 0) (Finset.mem_insert_self _ _) hs hρ
    (fun i hi => by
      have hn : i ≠ owner 0 ∧ i ≠ owner 1 := by
        simpa only [marked, Finset.mem_insert, Finset.mem_singleton, not_or] using hi
      exact ⟨K, hK, by simpa only [child, if_neg hn.1, if_neg hn.2] using hU,
        by simp only [child, if_neg hn.1, if_neg hn.2, hU, hV]⟩) hChildTest
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hRead (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _)) (hWOrd : W [] = K.value)
      (a : Fin d.external → JetLeg) :
      (Summable (fun z : (Fin d.external → Pt) × (Pt × Pt) =>
        ‖row W z.2 d.external a z.1‖)) ∧
      ∀ x : Fin d.external → Pt,
        F W d.external a x = sourceRGRawColorContraction g (r + 1) d (child W) d.external a x := by
    obtain ⟨h0, h1, h2⟩ := hPos W hW
    by_cases he : owner 0 = owner 1
    · have heq : Function.update (fun _ => W []) (owner 0) (routeBSmear₂ A B c W) = child W := by
        funext i
        by_cases hi : i = owner 0
        · subst i
          simp only [Function.update_self, child, ite_true, if_pos he]
        · simp only [Function.update_of_ne hi, child, ← he, if_neg hi]
      obtain ⟨hAbs, h⟩ := routeB_contactAllocation_smear_of_positionMass (g := g) G hs hρ d W K hK hWOrd
        A B c owner he h2 a
      refine ⟨hAbs, fun x => ?_⟩
      simpa only [heq, F, row] using h x
    · have heq : Function.update (Function.update (fun _ => W []) (owner 0)
          (routeBSmear₁ A (c 0) W)) (owner 1) (routeBSmear₁ B (c 1) W) = child W := by
        funext i
        by_cases hi : i = owner 0
        · subst i
          simp only [Function.update_of_ne he, Function.update_self, child, ite_true, if_neg he]
        · by_cases hj : i = owner 1
          · subst i
            simp only [Function.update_self, child, if_neg hi, ite_true]
          · simp only [Function.update_of_ne hi, Function.update_of_ne hj, child, if_neg hi, if_neg hj]
      obtain ⟨hAbs, h⟩ := routeB_splitAllocation_smear_of_positionMass (g := g) G hs hρ d W K hK hWOrd
        A B c owner he h0 h1 a
      refine ⟨hAbs, fun x => ?_⟩
      simpa only [heq, F, row] using h x
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have hReadU := hRead U hu hU
  have hReadV := hRead V hv hV
  refine ⟨?_, ?_⟩
  · intro W hW a
    rcases Set.mem_insert_iff.mp hW with rfl | h
    · exact (hReadU a).1
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact (hReadV a).1
  · intro φ hφ
    simpa only [(hReadU _).2, (hReadV _).2] using hEq φ hφ

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedColorTestReplacement
public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
import TiltedIsing.Impl.RG.RouteBProjectedContactAllocation
import all TiltedIsing.Impl.RG.RouteBSourceScale

/-! # Testing a singleton allocation after its anchor sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Smearing the marked child of a fixed singleton allocation preserves its
outgoing tested equality and pays for the joint anchor and position sum. -/
theorem routeB_singletonAllocation_smeared_tested_eq
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (U V : SourceWord → Raw) (K : JetKernel D.shell.p)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) (hU : U [] = K.value) (hV : V [] = K.value)
    (A : Pt → ℂ) (c : Fin 3) (root : Fin (r + 1))
    (hPos : ∀ W ∈ ({U,V} : Set _),
      Summable (fun z : Pt × (Fin (d.family.words root).length → JetLeg × Pt) =>
        ‖A z.1 * W [(z.1,c)] (d.family.words root).length (Prod.fst ∘ z.2) (Prod.snd ∘ z.2)‖))
    (hMarked : RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words root).length
      (routeBSmear₁ A c U) (routeBSmear₁ A c V)) :
    let g := sourceRGPairing D shells j
    let row (W : SourceWord → Raw) (z : Pt) : Raw := fun n a x =>
      A z * sourceRGRawColorContraction g (r + 1) d
        (Function.update (fun _ => W []) root (W [(z,c)])) n a x
    let F (W : SourceWord → Raw) : Raw := fun n a x => ∑' z, row W z n a x
    (∀ W ∈ ({U,V} : Set _), ∀ a : Fin d.external → JetLeg,
      Summable (fun z : (Fin d.external → Pt) × Pt => ‖row W z.2 d.external a z.1‖)) ∧
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D (j + 1)) d.external (F U) (F V) := by
  classical
  intro g row F
  let child (W : SourceWord → Raw) :=
    Function.update (fun _ => W []) root (routeBSmear₁ A c W)
  have hEq := sourceRGRawColorContraction_tested_eq_of_markedChildren D shells j H d
    (child U) (child V) {root} root (Finset.mem_singleton_self _) hs hρ
    (fun i hi => by
      have hi' : i ≠ root := by simpa only [Finset.mem_singleton] using hi
      exact ⟨K, hK, by simpa only [child, Function.update_of_ne hi'] using hU,
        by simp only [child, Function.update_of_ne hi', hU, hV]⟩)
    (fun i hi => by
      obtain rfl := Finset.mem_singleton.mp hi
      simpa only [child, Function.update_self] using hMarked)
  obtain ⟨_, ⟨G⟩⟩ := H.1
  have hRead (W : SourceWord → Raw) (hW : W ∈ ({U,V} : Set _)) (hEmpty : W [] = K.value)
      (a : Fin d.external → JetLeg) :
      (Summable (fun z : (Fin d.external → Pt) × Pt => ‖row W z.2 d.external a z.1‖)) ∧
      ∀ x, F W d.external a x = sourceRGRawColorContraction g (r + 1) d (child W) d.external a x := by
    let inK : Fin (r + 1) → Raw := fun _ => W []
    let Z (z : Pt) := routeBRawMul (A z) (W [(z,c)])
    obtain ⟨hAbs, hSum⟩ := sourceRGRawColorContraction_anchor_tsum_of_positionMass (g := g)
      G hs hρ d inK root Z (fun _ _ => ⟨K, hK, hEmpty⟩) (hPos W hW) a
    have hRow (z : Pt) (x : Fin d.external → Pt) :
        sourceRGRawColorContraction g (r + 1) d (Function.update inK root (Z z))
          d.external a x = row W z d.external a x := by
      let L := Function.update inK root (W [(z,c)])
      let w (i : Fin (r + 1)) := if i = root then A z else 1
      have hInputs : Function.update inK root (Z z) = fun i => routeBRawMul (w i) (L i) := by
        funext i
        by_cases hi : i = root
        · subst i
          simp only [Function.update_self, Z, w, L, ite_true]
        · funext n a x
          simp only [Function.update_of_ne hi, w, L, if_neg hi, routeBRawMul, one_mul]
      have hWeight : ∏ i, w i = A z := by
        simp only [w, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hInputs, routeB_colorContraction_mul, hWeight]
    refine ⟨hAbs.congr (fun z => congrArg norm (hRow z.2 z.1)), fun x => ?_⟩
    exact (tsum_congr (fun z => (hRow z x).symm)).trans (hSum x).symm
  have hu : U ∈ ({U,V} : Set _) := Set.mem_insert _ _
  have hv : V ∈ ({U,V} : Set _) := Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr rfl)
  have h1 := hRead U hu hU
  have h2 := hRead V hv hV
  refine ⟨?_, ?_⟩
  · intro W hW a
    rcases Set.mem_insert_iff.mp hW with rfl | h
    · exact (h1 a).1
    · obtain rfl := Set.mem_singleton_iff.mp h
      exact (h2 a).1
  · intro φ hφ
    simpa only [(h1 _).2, (h2 _).2] using hEq φ hφ

end TiltedIsing.Impl.RG.Packet3

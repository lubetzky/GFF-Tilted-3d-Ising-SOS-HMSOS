-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallKeepLabels
public import TiltedIsing.Impl.Interface.InterfaceBallBox
public import TiltedIsing.Impl.Interface.InterfacePlanarWindowClass
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionPlanarAgreement
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode

/-! # The restricted kernel of a ball agrees with its planar version

Corollary 6.14 [`cor:history-joint-diagonal`], `#kernel-law` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]: "By `lem:interface-perturbed-anchored-lifting`, the kernel depends only on the tiling in `B(o,r+C)` and agrees with the plane kernel when that ball embeds") and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Restrict geometric history groups to patterns contained in `W`").

-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

theorem interfaceBoxLower_ge (L : Fin 3 → ℤ) (ω : ℤ) (hω : 0 ≤ ω) (j : Fin 3) :
    L j - ω - 1 ≤ interfaceBoxLower L ω j := by
  unfold interfaceBoxLower
  by_cases h : j = 2
  · subst h; simp
  · rw [Function.update_of_ne h]; omega

theorem interfaceBoxUpper_le (U : Fin 3 → ℤ) (ω : ℤ) (hω : 0 ≤ ω) (j : Fin 3) :
    interfaceBoxUpper U ω j ≤ U j + ω + 1 := by
  unfold interfaceBoxUpper
  by_cases h : j = 2
  · subst h; simp
  · rw [Function.update_of_ne h]; omega

/-- The enlarged box lies within `m + ω + 2` of its center in every coordinate. -/
theorem interfaceSheet_close (cs c₀ : Cube) (m ω : ℤ) (hω : 0 ≤ ω)
    (hc₀ : c₀ ∈ planarHistory_boxWindow
      (interfaceBoxLower (fun j => cubeCoord cs j - m) ω)
      (interfaceBoxUpper (fun j => cubeCoord cs j + m) ω)) (j : Fin 3) :
    |cubeCoord c₀ j - cubeCoord cs j| ≤ m + ω + 2 := by
  have h := (planarHistory_mem_cubeBox _ _ c₀).mp hc₀ j
  have h1 : cubeCoord cs j - m - ω - 1 ≤
      interfaceBoxLower (fun j => cubeCoord cs j - m) ω j :=
    interfaceBoxLower_ge (fun j => cubeCoord cs j - m) ω hω j
  have h2 : interfaceBoxUpper (fun j => cubeCoord cs j + m) ω j ≤ cubeCoord cs j + m + ω + 1 :=
    interfaceBoxUpper_le (fun j => cubeCoord cs j + m) ω hω j
  rw [abs_le]
  constructor <;> omega

/-- **The restricted kernel of the ball agrees with its planar version** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).  For large `β` (the summability threshold of the restricted kernel and the
threshold of the contact perturbation `U`), a torus with `c n ≤ Θ₁, Θ₂`, a center `o`, a radius `r ≥ 0` in the
embedding regime `156 r + 380 < c n` (the source's `r ≤ c_* n` for large `n`), an observation set `A`, and an
enlargement `enlarge` that covers the expanded patterns (the `cover` clause), the weighted history sum of the
restricted kernel is finite and there are a chart `ch`, planar retained labels `keepPlane`, a bijection `e` of the
window histories with the planar window class of `ch` (`InterfacePlanarWindowClass`), and an observation `observe`
such that (i) the anchored history identification of `InterfacePerturbedPlanarAnchoredHistoryIdentification` holds
and (ii) the restricted kernel is the pushforward under `observe` of the normalized planar weights. -/
theorem interfacePerturbed_restrictedKernel_eq_planar_of_ball {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
        (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
        (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1)
        (hθ₁ : c * (n : ℝ) ≤ Θ₁) (hθ₂ : c * (n : ℝ) ≤ Θ₂)
        (o : FlatDiagonalTorus n Θ₁ Θ₂) (r : ℝ) (hr : 0 ≤ r)
        (hsmall : 156 * r + 380 < c * (n : ℝ))
        (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
        (_hA : A ⊆ sosTriangleBall n Θ₁ Θ₂ o (r / 2))
        (enlarge : Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ) →
          Finset (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
        (hcover : ∀ B, mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B),
      let triangles := sosTriangleBall n Θ₁ Θ₂ o r
      let W := interfacePerturbedWindowFaces φ triangles
      let keep := interfacePerturbedRetainClosedContactInWindow U hn M hM φ triangles
      let visible := interfacePerturbedWindowVisible A
      ∃ hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ⊤,
        ∃ (ch : InterfaceHistoryChart n Θ₁ Θ₂) (keepPlane : U.family.Label none → Prop)
          (e : InterfacePerturbedWindowHistories (φ := φ) (hφ := hφ) enlarge W ≃
            {H // H ∈ InterfacePlanarWindowClass ch enlarge W})
          (observe : {H // H ∈ InterfacePlanarWindowClass ch enlarge W} →
            Finset (Finset (Finset (@InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ)))),
          InterfacePerturbedPlanarAnchoredHistoryIdentification U hn M hM keep enlarge W visible
              (fun H => H ∈ InterfacePlanarWindowClass ch enlarge W) keepPlane e observe ∧
            let wp := fun H : {H // H ∈ InterfacePlanarWindowClass ch enlarge W} =>
              interfacePerturbedPlanarHistoryWeight U β keepPlane H.1
            ∃ (hp₀ : (∑' H, wp H) ≠ 0) (hp : (∑' H, wp H) ≠ ⊤),
              interfacePerturbedRestrictedKernelOfFiniteSum U β hn M hM keep enlarge W visible hfinite =
                (PMF.normalize wp hp₀ hp).map observe := by
  obtain ⟨β₀, hβ₀⟩ := interfacePerturbedKernelSummability U
  refine ⟨max β₀ U.threshold, ?_⟩
  intro β hβ n Θ₁ Θ₂ φ hφ hn M hM c hc hc1 hθ₁ hθ₂ o r hr hsmall A _hA enlarge hcover
  intro triangles W keep visible
  have hβ₁ : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ₂ : U.threshold ≤ β := le_trans (le_max_right _ _) hβ
  have hW : (W : Set _) ⊆ interfaceQuotientFaces n Θ₁ Θ₂ φ.1 := by
    intro q hq
    have hq' : q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ :=
      (Finset.mem_filter.mp (show q ∈ W from hq)).1
    simpa [interfacePositiveBudgetReferencePatch] using hq'
  have hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep W ≠ ⊤ :=
    hβ₀ β hβ₁ (hφ := hφ) hn M hM keep W hW
  -- a lift of the center and the numerical constants
  obtain ⟨ô, rfl⟩ : ∃ ô : DiagonalPoint, flatTorusProjection n Θ₁ Θ₂ ô = o :=
    QuotientAddGroup.mk_surjective o
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = ⌈3 * r⌉ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; exact Int.ceil_nonneg (by positivity)
  have hρ1 : (ρ : ℝ) < 3 * r + 1 := by rw [hρ]; exact Int.ceil_lt_add_one _
  obtain ⟨p0, hp0⟩ : ∃ p0 : HexCoord, p0 = (⌊ô.1⌋, ⌊ô.2⌋) := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R : ℤ, R = ρ + 4 := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℤ, m = 4 * (ρ + 6) := ⟨_, rfl⟩
  obtain ⟨ω, hω'⟩ : ∃ ω : ℤ, ω = 2 * m := ⟨_, rfl⟩
  obtain ⟨Kb, hKb'⟩ : ∃ Kb : ℤ, Kb = 26 * ρ + 160 := ⟨_, rfl⟩
  have hcn : c * (n : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := by positivity
    nlinarith
  have hR : 0 ≤ R := by omega
  have hm0 : 0 ≤ m := by omega
  have hω0 : 0 ≤ ω := by omega
  have hNz : 2 * R + 4 ≤ ((n : ℕ) : ℤ) := by
    have h1 : ((2 * R + 4 : ℤ) : ℝ) = 2 * (ρ : ℝ) + 12 := by
      have : 2 * R + 4 = 2 * ρ + 12 := by omega
      rw [this]; push_cast; ring
    have : ((2 * R + 4 : ℤ) : ℝ) < (n : ℝ) := by rw [h1]; linarith
    exact_mod_cast this.le
  have hnω : 4 * (ω : ℝ) + 16 < c * (n : ℝ) := by
    have h1 : (ω : ℝ) = 8 * (ρ : ℝ) + 48 := by
      have : ω = 8 * ρ + 48 := by omega
      rw [this]; push_cast; ring
    rw [h1]; linarith
  have hKb : 2 * (Kb + 2) < ((n : ℕ) : ℤ) := by
    have h1 : ((2 * (Kb + 2) : ℤ) : ℝ) = 52 * (ρ : ℝ) + 324 := by
      have : 2 * (Kb + 2) = 52 * ρ + 324 := by omega
      rw [this]; push_cast; ring
    have : ((2 * (Kb + 2) : ℤ) : ℝ) < (n : ℝ) := by rw [h1]; linarith
    exact_mod_cast this
  -- the window box
  obtain ⟨cs, hcs, hrep⟩ := interfaceWindow_center φ hφ ô r hr
  rw [← hp0, ← hρ] at hcs
  rw [← hρ] at hrep
  let Lb : Fin 3 → ℤ := fun j => cubeCoord cs j - m
  let Ub : Fin 3 → ℤ := fun j => cubeCoord cs j + m
  have hωj : ∀ j, Ub j - Lb j ≤ ω := fun j => by simp only [Ub, Lb]; omega
  have hWbox : ∀ q ∈ W, ∃ r' ∈ orientedReferenceFaces φ.1, r'.1.1 ∈ planarHistory_cubeBox Lb Ub ∧
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r' = q := by
    intro q hq
    obtain ⟨r', hr', hrq, hcl⟩ := hrep q hq
    refine ⟨r', hr', (planarHistory_mem_cubeBox _ _ _).mpr fun j => ?_, hrq⟩
    have := abs_le.mp (hcl j)
    simp only [Lb, Ub]
    constructor <;> omega
  -- the pattern of the ball
  let Mp := honeycombTorusMatchingEquiv n Θ₁ Θ₂ hn M
  have hL := diagonalLattice_hexL1_shortest n Θ₁ Θ₂
  have hT : ∀ y ∈ triangles, ∃ v : HexVertex, quotientHex (diagonalLattice n Θ₁ Θ₂) v = y ∧
      hexL1 v.1 p0 ≤ R := by
    intro y hy
    obtain ⟨v, hv, hv1⟩ := interfaceBallTriangle_lift n Θ₁ Θ₂ ô r y hy
    refine ⟨v, hv, ?_⟩
    rw [hp0, hR', hρ]; exact hv1
  have hdiam : ∀ v ∈ (ballPattern Mp p0 R).liftComponent (ballRoot Mp p0 R hR), ∀ c₀ ∈
      (interfaceWindowBoxChart n Θ₁ Θ₂ c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hωj hnω).W,
      |v.1.1 - (diagProj c₀).1| ≤ Kb ∧ |v.1.2 - (diagProj c₀).2| ≤ Kb := by
    intro v hv c₀ hc₀
    rw [ballPattern_liftComponent_eq Mp p0 R _ hR hNz hL] at hv
    have hv1 := ballSigma_hexL1_le Mp p0 R hv
    have hs0 := abs_le.mp (interfaceSheet_close cs c₀ m ω hω0 hc₀ 0)
    have hs1 := abs_le.mp (interfaceSheet_close cs c₀ m ω hω0 hc₀ 1)
    have hs2 := abs_le.mp (interfaceSheet_close cs c₀ m ω hω0 hc₀ 2)
    have e0 : ∀ c : Cube, cubeCoord c 0 = c.1 := fun c => rfl
    have e1 : ∀ c : Cube, cubeCoord c 1 = c.2.1 := fun c => rfl
    have e2 : ∀ c : Cube, cubeCoord c 2 = c.2.2 := fun c => rfl
    rw [e0, e0] at hs0
    rw [e1, e1] at hs1
    rw [e2, e2] at hs2
    unfold hexL1 at hv1 hcs
    have n1 := abs_nonneg (v.1.1 - p0.1)
    have n2 := abs_nonneg (v.1.2 - p0.2)
    have n3 := abs_nonneg ((diagProj cs).1 - p0.1)
    have n4 := abs_nonneg ((diagProj cs).2 - p0.2)
    have a1 := abs_le.mp (show |v.1.1 - p0.1| ≤ ρ + 5 by omega)
    have a2 := abs_le.mp (show |v.1.2 - p0.2| ≤ ρ + 5 by omega)
    have a3 := abs_le.mp (show |(diagProj cs).1 - p0.1| ≤ ρ + 6 by omega)
    have a4 := abs_le.mp (show |(diagProj cs).2 - p0.2| ≤ ρ + 6 by omega)
    simp only [diagProj] at a3 a4 ⊢
    constructor <;> rw [abs_le] <;> constructor <;> omega
  obtain ⟨keepPlane, e, observe, hid⟩ :=
    interfacePerturbedPlanarAnchoredHistoryIdentification_of_box_class U hn M hM
      (ballPattern Mp p0 R) (ballPattern_support_connected Mp p0 R hR)
      (ballPattern_containedIn Mp p0 R) (ballRoot Mp p0 R hR) 0
      (ballPattern_componentStabilizer_eq_bot Mp p0 R _ hR hNz hL) keep
      (fun x hx => interfaceKeepOver_of_ballPattern U hn M hM φ hφ triangles p0 R hR hNz hT x hx)
      visible c hc hc1 hθ₁ hθ₂ Lb Ub ω hω0 hωj hnω enlarge hcover W hWbox Kb hKb hdiam
  refine ⟨hfinite, _, keepPlane, e, observe, hid, ?_⟩
  exact interfacePerturbed_restrictedKernel_eq_planar_of_anchoredHistoryIdentification U β hβ₂ hn M hM
    keep enlarge W visible _ keepPlane e observe hfinite hid

end
end TiltedIsing.Impl.Interface

/-!
## Statement -- `interfacePerturbed_restrictedKernel_eq_planar_of_ball`

Source: Corollary 6.14 [`cor:history-joint-diagonal`], `#kernel-law` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], "the kernel depends only on the tiling in `B(o,r+C)` and agrees with the plane kernel when that ball embeds"), `eq:interface-perturbed-restricted-kernel` (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
Lean statement: PROVEN UNDER ONE FURTHER ASSUMPTION, `hcover` (the `cover` clause of the enlargement:
`mixedFamilyPattern interfacePerturbedExpandedPattern B ⊆ enlarge B`, to be supplied by the 
`interfaceWitnessEnlargement_cover`; `enlarge` is a parameter exactly as in
`interfacePerturbedRestrictedKernel_of_enlargement`). Quantifier order: perturbation `U`; `β₀`; `β ≥ β₀`; torus
`n Θ₁ Θ₂`, monotone reference `φ`, `3 ≤ n`, tiling `M ∈ gammaCompatible`; aspect constant `c ∈ (0, 1]` with
`c n ≤ Θ₁, Θ₂`; center `o`, radius `r ≥ 0` with `156 r + 380 < c n` (the source's smallness `r ≤ c_* n`, `n`
large: `c_* = c / 312`, `n > 800 / c`); observation set `A ⊆ B(o, r/2)`; `enlarge` with `hcover`. Conclusion: the
weighted history sum of the restricted kernel `keep = interfacePerturbedRetainClosedContactInWindow`,
`W = interfacePerturbedWindowFaces φ (sosTriangleBall o r)` is finite, and there are a chart `ch`, planar labels
`keepPlane`, a bijection `e` of the window histories onto `InterfacePlanarWindowClass ch enlarge W`, and `observe`,
with `InterfacePerturbedPlanarAnchoredHistoryIdentification` and the equality of the restricted kernel with the
`observe`-pushforward of the normalized planar weights `interfacePerturbedPlanarHistoryWeight`. `β₀` depends only on
`U`; the numerical constants `156, 380` do not depend on `U`, `φ`, `M`, `c`.
-/

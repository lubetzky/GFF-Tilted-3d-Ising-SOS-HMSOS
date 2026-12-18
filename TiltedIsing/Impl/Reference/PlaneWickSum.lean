-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBranchSumFlav
public import TiltedIsing.Impl.Reference.IntegrationSymbol
import Mathlib.Tactic

/-! # The sum over the number of incoming blocks

Step (b4-datum), sum over `r`.  The plane terms of the contracted retained subsets, summed over the
incoming labels of every order `r + 1` with the weights `((r + 1)!)⁻¹` of the plane coefficients,
form a summable family indexed by the sigma type of the tuples, whose sum is the sum of the symbols
of the canonical contracted one-input data (`r = 0`) and the canonical higher-input data
(`hasSum_branch_labels_self_flav`, `hasSum_branch_labels_branching_flav`) with the weights
`((r + 2)!)⁻¹` of `JetKernelIntegration.branchingPart`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters TiltedIsing.Impl.RG.Packet3
  TiltedIsing.Impl.RG.Weak51

section Labels

variable {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}}
  {b₀ : ℝ} (B : VacuumPacketOneMember W support s b₀)
  (i : W.weights × DressedSourceParameter s.val b₀) (z : ℕ → ℂ) (j : ℕ)
  {I : Type*} [Countable I] (deg : I → ℕ) (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool)
  (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (U : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ)

/-- The finite mass of the placed history densities of the retained subsets of degree `m + 2` of
the tuples of neutral blocks of order `r + 1`: the premise `hint` of the pre-trim identities. -/
@[expose] def PlaneHintAt (gc : ℂ) (m r : ℕ) (root : Fin (r + 1)) (factor : ℂ) : Prop :=
  ∀ ℓ : Fin (r + 1) → I,
    (∀ v, PlaneFlavourNeutral (packet7C3SelectedChart B i) (col (ℓ v))) →
    ∀ K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)),
    K.degree = m + 2 →
    ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
    Integrable (fun p : PlacedBlocks (fun v => deg (ℓ v)) (fun _ => 0) ×
        (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAt (packet7C3SelectedChart B i) gc j K.occurrences K.pick
        (fun a => (col (ℓ (K.pick (.inl a)).1) (K.pick (.inl a)).2).1)
        (fun a => (col (ℓ (K.pick (.inr (.inl a))).1) (K.pick (.inr (.inl a))).2).1)
        (fun v => dirs (ℓ v)) H.1.val H.2.val
        (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct (fun v => U (ℓ v))).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))

/-- The contracted plane terms of a tuple of order `r + 1`: the retained subsets with a positive
number of pairs. -/
@[expose] noncomputable def planeWickTerm (gc : ℂ) (c : ℕ → ℂ) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1)) (factor : ℂ)
    (ℓ : Fin (r + 1) → I) : ℂ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
      0 < K.pairs},
    planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
      (fun v => dirs (ℓ v)) α u root factor K.val

/-- The norms of the contracted plane terms of a tuple of order `r + 1`. -/
@[expose] noncomputable def planeWickNorm (gc : ℂ) (c : ℕ → ℂ) {m : ℕ} (α : Fin (m + 2) → Fin 4)
    (u : Fin (m + 2) → ℝ × ℝ) {r : ℕ} (root : Fin (r + 1)) (factor : ℂ)
    (ℓ : Fin (r + 1) → I) : ℝ :=
  ∑ K : {K : NativePositionRetainedSubset (fun v => deg (ℓ v)) (fun v => col (ℓ v)) //
      0 < K.pairs},
    ‖planeTerm (packet7C3SelectedChart B i) gc j c (fun v => col (ℓ v)) (fun v => U (ℓ v))
      (fun v => dirs (ℓ v)) α u root factor K.val‖

/-- The sum over the number of incoming blocks of the contracted pre-trim plane terms.  The family
`x ↦ ((x.1 + 1)!)⁻¹ * planeWickTerm …` over the sigma type of the tuples of order `r + 1`
is summable with sum the sum of the symbols of the canonical contracted one-input data and of the
higher-input data with the weights `((r + 2)!)⁻¹`.
PROVEN UNDER FURTHER ASSUMPTIONS: `hint`, `hsumP` and `hsumR` (finite mass of the plane terms in
every order and jointly in the order), `hVflav` (flavour balance of the input kernel), and the
hypotheses of `hasSum_branch_labels_self_flav` and `hasSum_branch_labels_branching_flav`. -/
theorem hasSum_wick_labels (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAt B i j deg col dirs U gc m r (0 : Fin (r + 1)) 1)
    (hflav : ∀ i' : I,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col i') ∨ U i' = 0)
    (hsumP : ∀ r : ℕ, Summable (planeWickNorm B i j deg col dirs U gc c α u
      (r := r) (0 : Fin (r + 1)) 1))
    (hsumR : Summable (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNorm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) :
    HasSum (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
        ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
          planeWickTerm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2)
      (∑' a : JetKernelOneStepCanonicalSelfIndex,
          (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u +
        ∑' r : ℕ, ((Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑' Dd : JetKernelOneStepColorDatum (r + 2),
            (JetKernel.oneStepColorContraction g (r + 2) Dd (fun _ => V)).symbol (m + 1) α u)) := by
  let f : (Σ r : ℕ, Fin (r + 1) → I) → ℂ := fun x =>
    ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
      planeWickTerm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2
  let L : ℕ → ℂ := fun r => Nat.casesOn r
    (∑' a : JetKernelOneStepCanonicalSelfIndex, (JetKernel.oneStepCanonicalSelf g a V).symbol
      (m + 1) α u)
    (fun r' => ∑' Dd : JetKernelOneStepColorDatum (r' + 2),
      (JetKernel.oneStepColorContraction g (r' + 2) Dd (fun _ => V)).symbol (m + 1) α u)
  let ω : ℕ → ℂ := fun r => (Nat.factorial (r + 1) : ℂ)⁻¹
  have hfib : ∀ r : ℕ, HasSum (fun ℓ : Fin (r + 1) → I => f ⟨r, ℓ⟩) (ω r * L r) := by
    intro r
    cases r with
    | zero =>
      have h0 := hasSum_branch_labels_self_flav B i z j deg col dirs U hz hdeg2 hdeven V S hκ0 hρ hV
        hExact hVflav c hInv hsize α u huA hcons gc hzj hzn 0 1 one_ne_zero (hint 0)
        (fun ℓ v => hflav (ℓ v)) (hsumP 0) g hg
      have h1 := h0.mul_left (ω 0)
      simpa [ω, L, f, planeWickTerm] using h1
    | succ r' =>
      have h0 := hasSum_branch_labels_branching_flav B i z j deg col dirs U (r := r' + 1)
        (Nat.le_add_left 1 r') hz hdeg2 hdeven V S hκ0 hρ hV hExact hVflav c hInv hsize α u huA
        hcons gc hzj hzn 0 1 one_ne_zero (hint (r' + 1)) (fun ℓ v => hflav (ℓ v))
        (hsumP (r' + 1)) g hg
      exact h0.mul_left (ω (r' + 1))
  have hf : Summable f := by
    refine Summable.of_norm_bounded hsumR fun x => ?_
    simp only [f, planeWickTerm, planeWickNorm, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hsig := hf.hasSum.sigma hfib
  have hshift := (hasSum_nat_add_iff' 1).mpr hsig
  have hω0 : ω 0 = 1 := by simp [ω]
  have h2 : ∑' r' : ℕ, ω (r' + 1) * L (r' + 1) = ∑' x, f x - ω 0 * L 0 := by
    have := hshift.tsum_eq
    simpa using this
  have h3 : ∑' x, f x = ω 0 * L 0 + ∑' r' : ℕ, ω (r' + 1) * L (r' + 1) := by
    rw [h2]
    ring
  rw [hω0, one_mul] at h3
  rw [show (∑' a : JetKernelOneStepCanonicalSelfIndex,
          (JetKernel.oneStepCanonicalSelf g a V).symbol (m + 1) α u +
        ∑' r : ℕ, ((Nat.factorial (r + 2) : ℂ)⁻¹ *
          ∑' Dd : JetKernelOneStepColorDatum (r + 2),
            (JetKernel.oneStepColorContraction g (r + 2) Dd (fun _ => V)).symbol (m + 1) α u)) =
      ∑' x, f x from h3.symm]
  exact hf.hasSum

/-- The pre-trim identity of one integration step: the symbol of the canonical integration at the
scale `j` is the sum over the carry labels (the input labels) and the contracted labels (the sigma
type of the tuples of order `r + 1`) of the plane label terms.  The first summand is the
label sum of the input kernel (`PlaneLeafSymbolInv`), the second `hasSum_wick_labels`, and the
integration symbol is `symbol_canonicalIntegration_of_shellControl`.
PROVEN UNDER FURTHER ASSUMPTIONS: those of `hasSum_wick_labels` and the flow hypotheses of
`symbol_canonicalIntegration_of_shellControl`: the normalization `ζ` within `ε ≤ 1 / 96` of `1`,
the reserve `hreserve`, and the smallness `(c₁ / cΓ) ‖V‖ ≤ 1` of the input norm. -/
theorem hasSum_integration_labels [JetSamplingKernel] (hz : ‖z j‖ < 1)
    [hU : ∀ ℓ, IsFiniteMeasure (U ℓ).variation]
    (hdeg2 : ∀ ℓ, 2 ≤ deg ℓ) (hdeven : ∀ ℓ, Even (deg ℓ))
    (V : JetKernel (packet7C3SelectedChart B i).shell.p)
    {κ ρ s' c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j)) κ s' c₁ cΓ)
    (hκ0 : 0 < κ) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s')
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius (packet7C3SelectedChart B i) j))
    (hVflav : V.ReferenceFlavorNeutral)
    (c : ℕ → ℂ) (hInv : PlaneLeafSymbolInv (packet7C3SelectedChart B i) deg col dirs U j c V)
    (hsize : PlaneLabelSizeData (packet7C3SelectedChart B i) deg dirs U
      (2 * infraredScale (packet7C3SelectedChart B i).shell j))
    {m : ℕ} (α : Fin (m + 2) → Fin 4) (u : Fin (m + 2) → ℝ × ℝ)
    (huA : ∀ k, momentumNorm ((packet7C3SelectedChart B i).A (u k)) <
      2 * infraredScale (packet7C3SelectedChart B i).shell j)
    (hcons : ∑ k, infraredPhysicalMomenta (packet7C3SelectedChart B i).shell.p α u k = 0)
    (gc : ℂ) (hzj : z j = nativeStepRatio (packet7C3SelectedChart B i) gc j)
    (hzn : ‖nativeStepRatio (packet7C3SelectedChart B i) gc j‖ ≤ 1 / 2)
    (hint : ∀ r : ℕ, PlaneHintAt B i j deg col dirs U gc m r (0 : Fin (r + 1)) 1)
    (hflav : ∀ i' : I,
      PlaneFlavourNeutral (packet7C3SelectedChart B i) (col i') ∨ U i' = 0)
    (hsumP : ∀ r : ℕ, Summable (planeWickNorm B i j deg col dirs U gc c α u
      (r := r) (0 : Fin (r + 1)) 1))
    (hsumR : Summable (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
      ((Nat.factorial (x.1 + 1) : ℝ)⁻¹) *
        planeWickNorm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2))
    (g : JetKernelOneStepPairingData (packet7C3SelectedChart B i).shell.p)
    (hg : g = sourceRGShellPairing (packet7C3SelectedChart B i)
      (criticalComplexShells (packet7C3SelectedChart B i) z true j))
    (ε : ℝ) (ζ : ℂ) (hε : ε ≤ 1 / 96) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hsmall : (c₁ / cΓ) * (V.normAt κ ρ s').toReal ≤ 1) :
    HasSum (Sum.elim
        (fun ℓ : I => c (m + 2) *
          planeLabelTerm (packet7C3SelectedChart B i) deg col dirs U (m + 2) ℓ α u)
        (fun x : (Σ r : ℕ, Fin (r + 1) → I) =>
          ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
            planeWickTerm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2))
      (((jetKernelCanonicalIntegration (fun _ : ℕ => g)).integration j V).symbol (m + 1) α u) := by
  have hwick := hasSum_wick_labels B i z j deg col dirs U hz hdeg2 hdeven V S hκ0 hρ hV hExact
    hVflav c hInv hsize α u huA hcons gc hzj hzn hint hflav hsumP hsumR g hg
  have hcar := hInv m α u huA hcons
  have hVfin : V.normAt κ ρ s' ≠ ⊤ := hV.ne
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg S.line_pos.le S.gram_pos.le
  subst hg
  have hint' := symbol_canonicalIntegration_of_shellControl S j ρ ε ζ hρ hε hζ hreserve V
    (V.normAt κ ρ s').toReal ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hVfin).ge hlam hsmall m α u
  rw [hint', add_assoc]
  let F : I → ℂ := fun ℓ => c (m + 2) *
    planeLabelTerm (packet7C3SelectedChart B i) deg col dirs U (m + 2) ℓ α u
  let Gf : (Σ r : ℕ, Fin (r + 1) → I) → ℂ := fun x =>
    ((Nat.factorial (x.1 + 1) : ℂ)⁻¹) *
      planeWickTerm B i j deg col dirs U gc c α u (0 : Fin (x.1 + 1)) 1 x.2
  have e1 : (Sum.elim F Gf ∘ Sum.inl) = F := rfl
  have e2 : (Sum.elim F Gf ∘ Sum.inr) = Gf := rfl
  have h1 : HasSum (Sum.elim F Gf ∘ Sum.inl) (V.symbol (m + 1) α u) := by
    rw [e1]
    exact hcar
  exact HasSum.sum (f := Sum.elim F Gf) h1 (by rw [e2]; exact hwick)

end Labels

end TiltedIsing.Impl.Reference.Packet7R1

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import Mathlib.Tactic

/-!
# Signed identification of the expanded root parts
 Joint coefficient convergence
is used only to regroup the root indices; normal mass estimates supply
it when these helpers are applied to the recursive tree families.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The expanded contracted one-child family sums to the actual
normalized self part, with no singleton-function multiplicity. -/
theorem jetKernelTree_selfPart_tsum_of_joint_summable
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hρ : 0 < ρ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hjoint : ∀ n a x, Summable (fun zi : JetKernelOneStepCanonicalSelfIndex × I =>
      ((JetKernel.oneStepCanonicalSelf (g h) zi.1 (K zi.2)).normalize ζ).value n a x)) :
    JetKernel.tsum (fun zi : JetKernelOneStepCanonicalSelfIndex × I =>
      (JetKernel.oneStepCanonicalSelf (g h) zi.1 (K zi.2)).normalize ζ) =
      (((jetKernelCanonicalIntegration g).selfPart h (JetKernel.tsum K)).normalize ζ) := by
  rw [jetKernelTree_tsum_prod _ hjoint]
  change JetKernel.tsum (fun z => JetKernel.tsum (fun i =>
    (JetKernel.oneStepCanonicalSelf (g h) z (K i)).normalize ζ)) =
      (JetKernel.tsum (fun z => JetKernel.oneStepCanonicalSelf (g h) z
        (JetKernel.tsum K))).normalize ζ
  rw [JetKernel.normalize_tsum]
  congr 1
  funext z
  rw [S.self_tsum ρ hρ z K hK, JetKernel.normalize_tsum]

set_option backward.isDefEq.respectTransparency false in
/-- Every arity, datum and child tuple in the branching root sum is
identified with the actual normalized branching part. -/
theorem jetKernelTree_branchingPart_tsum_of_joint_summable
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hρ : 0 < ρ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hjoint : ∀ n a x, Summable (fun t =>
      (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) h K ζ t).value n a x)) :
    JetKernel.tsum (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) h K ζ) =
      (((jetKernelCanonicalIntegration g).branchingPart h (JetKernel.tsum K)).normalize ζ) := by
  let G := jetKernelCanonicalIntegration g
  have hr (r : ℕ) : ∀ n a x, Summable (fun choice : G.branchingDatum h (r + 2) ×
      (Fin (r + 2) → I) => (jetKernelTreeBranchingTerm G h K ζ ⟨r,choice⟩).value n a x) :=
    fun n a x => (hjoint n a x).sigma_factor r
  rw [jetKernelTree_tsum_sigma _ hjoint]
  have he (r : ℕ) : JetKernel.tsum (fun choice : G.branchingDatum h (r + 2) ×
      (Fin (r + 2) → I) => jetKernelTreeBranchingTerm G h K ζ ⟨r,choice⟩) =
      JetKernel.tsum (fun d : G.branchingDatum h (r + 2) =>
        ((G.branching h (r + 2) d (fun _ => JetKernel.tsum K)).smul
          ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ) := by
    rw [jetKernelTree_tsum_prod _ (hr r)]
    congr 1
    funext d
    change JetKernelOneStepColorDatum (r + 2) at d
    have ht := S.vertex_tsum ρ hρ d (fun _ => I) (fun _ => K) (fun _ => hK)
    change JetKernel.tsum (fun t : Fin (r + 2) → I =>
      ((JetKernel.oneStepColorContraction (g h) (r + 2) d (fun i => K (t i))).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ) =
      ((JetKernel.oneStepColorContraction (g h) (r + 2) d (fun _ => JetKernel.tsum K)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ
    rw [ht, jetKernelTree_smul_tsum, JetKernel.normalize_tsum]
  trans JetKernel.tsum (fun r => JetKernel.tsum (fun d : G.branchingDatum h (r + 2) =>
      ((G.branching h (r + 2) d (fun _ => JetKernel.tsum K)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normalize ζ))
  · congr 1
    funext r
    exact he r
  · rw [JetKernelIntegration.branchingPart, JetKernel.normalize_tsum]
    congr 1
    funext r
    exact (JetKernel.normalize_tsum _ ζ).symm

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_selfPart_tsum_of_joint_summable`

```lean
theorem jetKernelTree_selfPart_tsum_of_joint_summable
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hρ : 0 < ρ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hjoint : ∀ n a x, Summable (fun zi : JetKernelOneStepCanonicalSelfIndex × I =>
      ((JetKernel.oneStepCanonicalSelf (g h) zi.1 (K zi.2)).normalize ζ).value n a x)) :
    JetKernel.tsum (fun zi : JetKernelOneStepCanonicalSelfIndex × I =>
      (JetKernel.oneStepCanonicalSelf (g h) zi.1 (K zi.2)).normalize ζ) =
      (((jetKernelCanonicalIntegration g).selfPart h (JetKernel.tsum K)).normalize ζ)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_branchingPart_tsum_of_joint_summable`

```lean
theorem jetKernelTree_branchingPart_tsum_of_joint_summable
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl (g h) κ s c₁ cΓ)
    (hρ : 0 < ρ) {I : Type*} (K : I → JetKernel p) (ζ : ℂ)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hjoint : ∀ n a x, Summable (fun t =>
      (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) h K ζ t).value n a x)) :
    JetKernel.tsum (jetKernelTreeBranchingTerm (jetKernelCanonicalIntegration g) h K ζ) =
      (((jetKernelCanonicalIntegration g).branchingPart h (JetKernel.tsum K)).normalize ζ)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/

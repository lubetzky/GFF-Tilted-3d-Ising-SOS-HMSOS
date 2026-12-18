-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic

/-!
# The second derivative of a function of four sources composed with a linear map

Pure calculus for `ReferenceRunBilinear.lean`. The coupled scalar of the two-source plane run
with chirality coefficients `a₁, a₂ : Bool → ℂ` is `t ↦ G (A t)`, where `G: (Fin 4 → ℂ) → ℂ` is the
scalar of the four-source labelled family and
`A t = (t₀ a₁(+), t₀ a₁(−), t₁ a₂(+), t₁ a₂(−))` (`packet8FourSourceMap`). If `G` is `C²` at `0`, the
mixed derivative `∂₀∂₁` of `G ∘ A` at `0` is `D²G(0)(A e₀, A e₁)`
(`iteratedFDeriv_two_comp_clm`), hence bilinear in `(a₁, a₂)`
(`iteratedFDeriv_two_comp_fourSourceMap`).
-/

@[expose] public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51

noncomputable section

/-- The second iterated derivative at `0` of `G ∘ A`, `A` continuous linear, `G` of class `C²` at
`A 0 = 0`: it is `D²G(0)` composed with `A` in both slots. -/
theorem iteratedFDeriv_two_comp_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) {G : F → ℂ}
    (hG : ContDiffAt ℂ 2 G 0) :
    iteratedFDeriv ℂ 2 (G ∘ A) 0 = (iteratedFDeriv ℂ 2 G 0).compContinuousLinearMap fun _ => A := by
  have hev : ∀ᶠ y in nhds (0 : F), ContDiffAt ℂ 2 G y := hG.eventually (by simp)
  obtain ⟨s, hs, hso, hs0⟩ := eventually_nhds_iff.1 hev
  have hGs : ContDiffOn ℂ 2 G s := fun y hy => (hs y hy).contDiffWithinAt
  have hAo : IsOpen (A ⁻¹' s) := hso.preimage A.continuous
  have hA0 : A 0 ∈ s := by simpa using hs0
  have h := A.iteratedFDerivWithin_comp_right hGs hso.uniqueDiffOn hAo.uniqueDiffOn hA0
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hAo (by simpa using hA0)] at h
  have h2 : iteratedFDerivWithin ℂ 2 G s (A 0) = iteratedFDeriv ℂ 2 G (A 0) :=
    iteratedFDerivWithin_of_isOpen 2 hso hA0
  rw [h2] at h
  simpa using h

/-- The four-source linear map of the coupling: `t ↦ (t₀ a₁(+), t₀ a₁(−), t₁ a₂(+), t₁ a₂(−))`
(`Bool`: `true = +`). -/
def packet8FourSourceMap (a₁ a₂ : Bool → ℂ) : (Fin 2 → ℂ) →L[ℂ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => ![t 0 * a₁ true, t 0 * a₁ false, t 1 * a₂ true, t 1 * a₂ false]
      map_add' := fun t s => by
        ext n; fin_cases n <;> simp [add_mul]
      map_smul' := fun c t => by
        ext n; fin_cases n <;> simp [mul_assoc] }

theorem packet8FourSourceMap_apply (a₁ a₂ : Bool → ℂ) (t : Fin 2 → ℂ) :
    packet8FourSourceMap a₁ a₂ t =
      ![t 0 * a₁ true, t 0 * a₁ false, t 1 * a₂ true, t 1 * a₂ false] := rfl

/-- The image of the first source direction: `(a₁(+), a₁(−), 0, 0)`. -/
def packet8SrcVec₁ (a : Bool → ℂ) : Fin 4 → ℂ := ![a true, a false, 0, 0]

/-- The image of the second source direction: `(0, 0, a₂(+), a₂(−))`. -/
def packet8SrcVec₂ (a : Bool → ℂ) : Fin 4 → ℂ := ![0, 0, a true, a false]

theorem packet8FourSourceMap_e₀ (a₁ a₂ : Bool → ℂ) :
    packet8FourSourceMap a₁ a₂ (Pi.single 0 1) = packet8SrcVec₁ a₁ := by
  ext n; fin_cases n <;> simp [packet8FourSourceMap_apply, packet8SrcVec₁]

theorem packet8FourSourceMap_e₁ (a₁ a₂ : Bool → ℂ) :
    packet8FourSourceMap a₁ a₂ (Pi.single 1 1) = packet8SrcVec₂ a₂ := by
  ext n; fin_cases n <;> simp [packet8FourSourceMap_apply, packet8SrcVec₂]

theorem packet8SrcVec₁_expand (a : Bool → ℂ) :
    packet8SrcVec₁ a = ∑ ω, a ω • packet8SrcVec₁ (Pi.single ω 1) := by
  ext n; fin_cases n <;> simp [packet8SrcVec₁]

theorem packet8SrcVec₂_expand (a : Bool → ℂ) :
    packet8SrcVec₂ a = ∑ ω, a ω • packet8SrcVec₂ (Pi.single ω 1) := by
  ext n; fin_cases n <;> simp [packet8SrcVec₂]

/-- **Bilinearity of the mixed derivative of the coupled function.** For `G` of class `C²` at `0`,
`∂₀∂₁ (G ∘ A_{a₁ a₂}) (0) = ∑_{ω₁ ω₂} a₁(ω₁) a₂(ω₂) ∂₀∂₁ (G ∘ A_{δ_{ω₁} δ_{ω₂}}) (0)`. -/
theorem iteratedFDeriv_two_comp_fourSourceMap {G : (Fin 4 → ℂ) → ℂ}
    (hG : ContDiffAt ℂ 2 G 0) (a₁ a₂ : Bool → ℂ) :
    iteratedFDeriv ℂ 2 (fun t : Fin 2 → ℂ => G (packet8FourSourceMap a₁ a₂ t)) 0
        (fun i : Fin 2 => Pi.single i (1 : ℂ)) =
      ∑ ω₁, ∑ ω₂, a₁ ω₁ * a₂ ω₂ *
        iteratedFDeriv ℂ 2 (fun t : Fin 2 → ℂ =>
          G (packet8FourSourceMap (Pi.single ω₁ 1) (Pi.single ω₂ 1) t)) 0
          (fun i : Fin 2 => Pi.single i (1 : ℂ)) := by
  have key : ∀ b₁ b₂ : Bool → ℂ,
      iteratedFDeriv ℂ 2 (fun t : Fin 2 → ℂ => G (packet8FourSourceMap b₁ b₂ t)) 0
        (fun i : Fin 2 => Pi.single i (1 : ℂ)) =
      fderiv ℂ (fderiv ℂ G) 0 (packet8SrcVec₁ b₁) (packet8SrcVec₂ b₂) := fun b₁ b₂ => by
    have h := iteratedFDeriv_two_comp_clm (packet8FourSourceMap b₁ b₂) hG
    change iteratedFDeriv ℂ 2 (G ∘ packet8FourSourceMap b₁ b₂) 0 _ = _
    rw [h]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]
    simp only [packet8FourSourceMap_e₀, packet8FourSourceMap_e₁]
  simp only [key]
  rw [packet8SrcVec₁_expand a₁, packet8SrcVec₂_expand a₂]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
  ring

end

end TiltedIsing.Impl.RG.Weak51


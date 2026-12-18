-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitNativeChartCaps
import Mathlib.Tactic

/-! # A prescribed site cap for the native unary UV patch activity -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge
open scoped Classical ENNReal Topology

/-- Thin and fat prices of the original UV interaction input, each
with the determinant and incomplete stencil count of its own patch. -/
@[expose] noncomputable def uvUnaryTorusPatchActivity
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (η M : ℝ)
    (chart : ∀ x : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (x : TorusFirstTreesInput T J) : ℝ :=
  ∑ tag, vacuumTorusEndpointSplitMass Q hT w y tag x /
      ‖((chart x tag).patchMatrix w y).det‖ *
    (Real.exp (η * (chart x tag).n) *
      (1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
        Fintype.card (chart x tag).selected.Residual)

private theorem uvUnaryTorusPatchActivity_ofReal
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) {η M : ℝ} (hη : 0 < η)
    (chart : ∀ x : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (x : TorusFirstTreesInput T J) :
    ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x) =
      ∑ tag, ENNReal.ofReal (vacuumTorusEndpointSplitMass Q hT w y tag x /
        ‖((chart x tag).patchMatrix w y).det‖ *
        (Real.exp (η * (chart x tag).n) *
          (1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
            Fintype.card (chart x tag).selected.Residual)) := by
  unfold uvUnaryTorusPatchActivity
  apply ENNReal.ofReal_sum_of_nonneg
  intro tag _
  have hcoeff : 0 ≤ vacuumTorusEndpointSplitMass Q hT w y tag x := by
    cases x <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
  positivity

private theorem ofReal_le_rootedWeight_of_mem {X : Type*} {z : X} {S : Finset X}
    {v : ℝ} (hv : 0 ≤ v) (hz : z ∈ S) :
    ENNReal.ofReal v ≤ TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S := by
  have hc : 1 ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨z,hz⟩
  unfold TiltedIsing.Impl.rootedTreeExpWeight
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hv,
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg hv (Nat.cast_nonneg _)), EReal.exp_coe]
  apply ENNReal.ofReal_le_ofReal
  calc
    v ≤ v * S.card := le_mul_of_one_le_right hv hc
    _ ≤ Real.exp (v * S.card) := (Real.add_one_le_exp _).trans' (by linarith)

private theorem reservedPatchAtSite_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) {η M σ v a : ℝ} (hη : 0 < η) (hv : 0 ≤ v)
    (chart : ∀ x : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern x))
    (z : QuotientHexVertex (rgPeriodLattice T.basis)) (x : TorusFirstTreesInput T J) :
    (if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
      ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
    else 0) * ENNReal.ofReal v ≤
    if z ∈ torusFirstTreesInputSupport x then
      (ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
        ∑ tag, ENNReal.ofReal ((if x.isRight then a else 1) *
          vacuumTorusEndpointSplitMass Q hT w y tag x /
          ‖((chart x tag).patchMatrix w y).det‖ *
          (Real.exp (η * (chart x tag).n) *
            (1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)) ^
              Fintype.card (chart x tag).selected.Residual))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport x)
    else 0 := by
  by_cases hx : z ∈ torusFirstTreesInputSupport x ∧ x.isLeft
  · rw [if_pos hx, if_pos hx.1]
    have hRight : ¬ x.isRight = true := by
      obtain ⟨_,hleft⟩ := hx
      cases x
      · exact Bool.false_ne_true
      · cases hleft
    simp only [if_neg hRight, one_mul]
    rw [uvUnaryTorusPatchActivity_ofReal Q hT w y hη chart x]
    exact mul_le_mul_of_nonneg_left (ofReal_le_rootedWeight_of_mem hv hx.1) bot_le
  · rw [if_neg hx, zero_mul]
    exact bot_le

/-- A prescribed positive site budget is available for the size-reserved
native patch activity at empty word. The root weight in the native
pressure theorem pays the branching normalization on every support
containing the specified site. -/
theorem uvUnaryTorusPatchActivity_siteCap_eventually
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {p M σ B : ℝ} (hp : 0 < p) (hM : 0 ≤ M) (hσ : 0 ≤ σ) (hσp : σ ≤ p / 4)
    (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ η = p / 16 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ (w : LiquidHoneycombWeights), p ≤ freeDimerPressure w →
            ∀ J : Finset (RGTorusEdgeOrbit T),
            ∃ chart : ∀ x : TorusFirstTreesInput T J, Bool →
                TorusFirstTreesInputChart (torusFirstTreesInputPattern x),
              ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
                (∀ x tag, vacuumTorusEndpointSplitMass Q hT w y tag x ≠ 0 →
                  ‖((chart x tag).patchMatrix w y).det‖ ≠ 0) ∧
                ∀ z, (∑' x : TorusFirstTreesInput T J,
                  if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
                    ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
                      ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
                  else 0) ≤ ENNReal.ofReal B := by
  let G := B⁻¹
  have hG : 0 < G := inv_pos.mpr hB
  obtain ⟨η,v,d,a,hη,hv,hd,_,_,hηp,hbranch,hcold⟩ :=
    fieldTorusNativeChartCaps_of_externalInputs F hexistence hparity hp hM hG.le hσ hσp
  have hbranchReal : 4 * (G * d / v) ≤ 1 / 4 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 4)).mp
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG.le, ENNReal.ofReal_ofNat]
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using hbranch
  have hbudget : d ≤ B * v := by
    rw [show G * d / v = d / (B * v) by dsimp only [G]; ring] at hbranchReal
    exact (div_le_one (mul_pos hB hv)).mp (by linarith)
  refine ⟨η,hη,hηp,?_⟩
  filter_upwards [hcold] with β hcold
  intro D hβ
  obtain ⟨N₀,hcold⟩ := hcold hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN w hw J
  obtain ⟨chart,hchart⟩ := hcold ξ hξ Q hT hN w hw J
  refine ⟨chart,?_⟩
  intro y hy₀ hy₁ hy₂
  obtain ⟨hdet,hsite⟩ := hchart y hy₀ hy₁ hy₂
  refine ⟨hdet,?_⟩
  intro z
  let A (x : TorusFirstTreesInput T J) :=
    if z ∈ torusFirstTreesInputSupport x ∧ x.isLeft then
      ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize x)) *
        ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w y η M chart x)
    else 0
  change (∑' x, A x) ≤ ENNReal.ofReal B
  rw [← ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hv) ENNReal.ofReal_ne_top]
  rw [mul_comm (ENNReal.ofReal v) (∑' x, A x), mul_comm (ENNReal.ofReal v) (ENNReal.ofReal B),
    ← ENNReal.tsum_mul_right, ← ENNReal.ofReal_mul hB.le]
  exact (ENNReal.tsum_le_tsum
    (reservedPatchAtSite_le Q hT w y (M := M) (σ := σ) (a := a) hη hv.le chart z)).trans
    ((hsite z).trans (ENNReal.ofReal_le_ofReal hbudget))

end TiltedIsing.Impl.RG.Packet3

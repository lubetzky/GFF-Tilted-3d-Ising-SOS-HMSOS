-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRootedOrderSize
import Mathlib.Tactic

/-! # Rooted chart sum over all connected orders at a charged source word -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Matrix Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => (Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E)

/-- The full spatially weighted series of shell-zero histories, at a
fixed positive labelled source word. The source factorial pays the
whole allocation count with a common constant across word lengths.
Each primitive keeps its endpoint-size charge. -/
theorem physicalT3_uvSourcedChartRootedSeries_sizeMass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} {m : ℕ} (e : Fin (m+1) → E)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a t κ s σ : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1) (ht : 0 ≤ t)
    (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights y).det‖ ≠ 0)
    (Gline δ : ℝ≥0∞) {v : ℝ} (hv : 0 < v) :
    let U (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) := {p : Fin (k+1) → TorusFirstTreesInput T J[T,E] // VacuumTorusAllocationIncident e owner p}
    let K := 4 * Real.exp 4
    let α := κ * Real.sqrt s
    let base (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
        (fun _ : Fin 1 => p) 0).length : ℝ))) *
        ENNReal.ofReal ((if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights y η M chart p)
    let reserve (p : TorusFirstTreesInput T J[T,E]) :=
      Real.exp (2 * κ * Real.sqrt s * (torusFirstTreesInputSupport p).card + σ * vacuumTorusInputSize p)
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    (∀ k owner, ∀ p : U k owner, ∀ h : UVNativeTupleHistory p.val, uvPrincipalAllocatedPatchPrice (E := E) C
      chart cut.cutoff.weights y η M (h.assign (n := 1) (fun _ => 0))) →
    (∀ x, (∑' y, line x y) ≤ Gline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      (ENNReal.ofReal (reserve p) * base p) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    4 * (Gline * δ / ENNReal.ofReal v) ≤ 1/4 →
    let src j := torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val)).1.val.1
    let emit {k owner} (p : U k owner) (h : UVNativeTupleHistory p.val) i := torusFirstStepModeQuotientEquiv T (h.emitter i).2.1
    let spatial {k owner} (p : U k owner) (h : UVNativeTupleHistory p.val) :=
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] (Sum.elim src (emit p h))) +
        σ * ∑ i, vacuumTorusInputSize (p.val i))
    let row {k owner} (p : U k owner) (h : UVNativeTupleHistory p.val) :=
      ((t^h.degree * (spatial p h * a^(m+1)) : ℝ) : ℂ) *
        physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e (h.assign (n := 1) (fun _ => 0)) owner
    (∑' k : ℕ, ∑ owner : Fin (m+1) → Fin (k+1),
      ∑' i : Σ p : U k owner, UVNativeTupleHistory p.val, ENNReal.ofReal ‖row i.1 i.2‖) ≤ 12 * δ := by
  intro U K α base reserve line hpatch hline hactivity hbranch src emit spatial row
  have hsum k (owner : Fin (m+1) → Fin (k+1)) :
      (∑' i : Σ p : U k owner, UVNativeTupleHistory p.val, ENNReal.ofReal ‖row i.1 i.2‖) ≤
        δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) :=
    physicalT3_uvSourcedChartRootedOrder_sizeMass_le_of_patchPrices Q hT cut y C e owner chart
      (σ := σ) hη ha ha₁ ht hκ hs hdet Gline δ hv (hpatch k owner) hline hactivity hbranch
  have hnum (k : ℕ) :
      (((k+1 : ℝ)^(m+1) / (m+1).factorial) * (1/4)^k) ≤ 3 * (3/4)^k := by
    have h := Real.pow_div_factorial_le_exp (k+1 : ℝ) (show 0 ≤ (k+1 : ℝ) by positivity) (m+1)
    have hExp : Real.exp (k+1 : ℝ) = Real.exp 1 * Real.exp 1 ^ k := by
      rw [add_comm, Real.exp_add, ← Real.exp_nat_mul, mul_one]
    rw [hExp] at h
    have hB : Real.exp 1 * Real.exp 1^k ≤ 3 * (3 : ℝ)^k :=
      mul_le_mul Real.exp_one_lt_three.le
        (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _)
        (pow_nonneg (Real.exp_nonneg _) _) (by norm_num)
    calc
      _ ≤ (3 * (3:ℝ)^k) * (1/4)^k := mul_le_mul_of_nonneg_right (h.trans hB) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  have hnumENN (k : ℕ) :
      ((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k ≤ 3 * (3/4)^k := by
    have h := ENNReal.ofReal_le_ofReal (hnum k)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/4),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3/4)] at h
    simpa [ENNReal.ofReal_add, ENNReal.ofReal_div_of_pos] using h
  calc
    _ ≤ ∑' k : ℕ, ∑ _owner : Fin (m+1) → Fin (k+1), δ * (1/4)^k / ((m+1).factorial : ℝ≥0∞) :=
      ENNReal.tsum_le_tsum fun k => Finset.sum_le_sum fun owner _ => hsum k owner
    _ ≤ ∑' k : ℕ, δ * (3 * (3/4)^k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      rw [div_eq_mul_inv]
      calc
        _ = δ * (((k+1 : ℝ≥0∞)^(m+1) / ((m+1).factorial : ℝ≥0∞)) * (1/4)^k) := by
          simp only [div_eq_mul_inv]
          ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (hnumENN k)
    _ = _ := by
      simp only [← mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have h : (1 - (3/4 : ℝ≥0∞))⁻¹ = 4 := by
        rw [show (3/4 : ℝ≥0∞) = ENNReal.ofReal (3/4 : ℝ) by
              rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
              norm_num,
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num : (0 : ℝ) ≤ 3/4),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 1-3/4)]
        norm_num
      rw [h, mul_assoc]
      norm_num [mul_comm]

end TiltedIsing.Impl.RG.Packet3

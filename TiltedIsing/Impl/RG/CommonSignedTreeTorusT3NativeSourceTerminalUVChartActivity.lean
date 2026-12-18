-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongPressure
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterHistory
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import TiltedIsing.Impl.RG.PropFermionInput
import TiltedIsing.Impl.RG.TorusFirstTreesSourceBounds
import Mathlib.Tactic

/-! # The rooted UV chart reserve per lozenge -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge
open scoped ENNReal

/-- The primitive diameter cost, the complete field-slot price and the
rooted tree reserve together give one size exponential on each actual
shell-zero input. This identity also covers a free-source edge. -/
theorem physicalT3_uvSourcedChartActivity_eq_sizeWeight
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesInput T J) (A : ℝ≥0∞) (κ s t K v : ℝ) (hv : 0 ≤ v) :
    let S := torusFirstTreesInputSupport p
    let word := physicalTorusOuterWords (fun _ : Fin 1 => p) 0
    (ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s * S.card)) *
      (ENNReal.ofReal (Real.exp ((t*K) * word.length)) * A)) *
      TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) S =
        ENNReal.ofReal (Real.exp ((4 * κ * Real.sqrt s + 2 * (t*K) + 2 * v) *
          vacuumTorusInputSize p)) * A := by
  intro S word
  let P := torusFirstTreesInputPattern p
  have hP : (rgTorusPatternSize P : ℝ) = vacuumTorusInputSize p := by
    cases p with
    | inl P => rfl
    | inr f => simp [P, torusFirstTreesInputPattern, vacuumTorusInputSize]
  have hS : (S.card : ℝ) = 2 * vacuumTorusInputSize p := by
    dsimp only [S]
    rw [← torusFirstTrees_inputPattern_support, rgTorusPatternSupport_card, Nat.cast_mul, hP]
    norm_num
  have hword : (word.length : ℝ) = 2 * vacuumTorusInputSize p := by
    have hlen (l : List (RGTorusEdgeOrbit T)) :
        (l.flatMap torusFirstTreesPatternEdgeWord).length = 2 * l.length := by
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.flatMap_cons, List.length_append, ih, torusFirstTreesPatternEdgeWord,
          List.length_cons, List.length_nil]
        omega
    change ((P.val.toList.flatMap torusFirstTreesPatternEdgeWord).length : ℝ) = _
    rw [hlen, Finset.length_toList, Nat.cast_mul, Nat.cast_ofNat]
    exact congrArg (2 * ·) hP
  rw [firstTreeExpWeight_ofReal v hv, hS, hword]
  calc
    _ = (ENNReal.ofReal (Real.exp (2 * κ * Real.sqrt s * (2 * vacuumTorusInputSize p))) *
        ENNReal.ofReal (Real.exp ((t*K) * (2 * vacuumTorusInputSize p))) *
        ENNReal.ofReal (Real.exp (v * (2 * vacuumTorusInputSize p)))) * A := by ac_rfl
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 3
      ring

/-- On the free-source summand the weighted incident activity is
uniform in the support size. A root has at most three incident labelled
edges, and each free primitive uses the ordinary one-edge chart. -/
theorem physicalT3_uvSourcedChartFreeActivity_le
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) {J : Finset (RGTorusEdgeOrbit T)}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ j, ‖y j‖ = 1)
    (chart : ∀ p : TorusFirstTreesInput T J, Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hchart : ∀ (e : J) tag, chart (.inr e) tag =
      TorusFirstTreesInputChart.ordinary (torusFirstTreesInputPattern (.inr e : TorusFirstTreesInput T J)))
    {a η M σ : ℝ} (ha : 0 ≤ a) (hη : 0 < η) (hM : 0 ≤ M)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let K := 1 + (4 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    (∑' e : J, if x ∈ rgTorusEdgeOrbitSupport e.val then ENNReal.ofReal (Real.exp σ) *
      ENNReal.ofReal (a * uvUnaryTorusPatchActivity Q hT w y η M chart (.inr e))
      else 0) ≤ 3 * ENNReal.ofReal (Real.exp σ * (a * (Real.exp η * K))) := by
  classical
  intro K
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  have hbound (e : J) : uvUnaryTorusPatchActivity Q hT w y η M chart (.inr e) ≤ Real.exp η * K := by
    let P := torusFirstTreesInputPattern (.inr e : TorusFirstTreesInput T J)
    let c := TorusFirstTreesInputChart.ordinary P
    have hn : c.n = 1 := by
      rw [c.size_eq]
      simp [P, torusFirstTreesInputPattern, torusFirstTreesFreeSourcePattern]
    have hr : Fintype.card c.selected.Residual ≤ 1 := by
      have hc := Fintype.card_le_of_injective (fun i : c.selected.Residual => i.val) Subtype.val_injective
      exact hc.trans_eq (by rw [Fintype.card_fin, hn])
    have hpart : uvUnaryTorusPatchActivity Q hT w y η M chart (.inr e) =
        ‖rgBerezinEdgeCoefficient T w y e.val‖ * (Real.exp η * K ^ Fintype.card c.selected.Residual) := by
      unfold uvUnaryTorusPatchActivity
      rw [Fintype.sum_bool, hchart e true, hchart e false]
      change (0 / ‖(c.patchMatrix w y).det‖ * _) +
          (‖rgBerezinEdgeCoefficient T w y e.val‖ / ‖(c.patchMatrix w y).det‖ *
            (Real.exp (η * c.n) * K ^ Fintype.card c.selected.Residual)) = _
      have hηn : η * (c.n : ℝ) = η := by simp only [hn, Nat.cast_one, mul_one]
      rw [TorusFirstTreesInputChart.ordinary_patchMatrix, Matrix.det_one, norm_one, hηn]
      simp
    rw [hpart]
    have hpow : K ^ Fintype.card c.selected.Residual ≤ K := by
      simpa only [pow_one] using pow_le_pow_right₀ hK hr
    exact mul_le_mul (rgBerezinEdgeCoefficient_norm_le_one w y hy T e.val)
      (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)) (by positivity) zero_le_one |>.trans_eq (one_mul _)
  rw [tsum_fintype, ← Finset.sum_filter]
  let U := (Finset.univ : Finset J).filter (fun e => x ∈ rgTorusEdgeOrbitSupport e.val)
  have hcard : U.card ≤ 3 := by
    have hsub : U.image Subtype.val ⊆ J.filter (fun e => x ∈ rgTorusEdgeOrbitSupport e) := by
      intro e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨f.property, (Finset.mem_filter.mp hf).2⟩
    rw [← Finset.card_image_of_injective U Subtype.val_injective]
    exact (Finset.card_le_card hsub).trans (torusFirstTrees_freeSource_incident_card J x)
  calc
    _ ≤ ∑ _ ∈ U, ENNReal.ofReal (Real.exp σ * (a * (Real.exp η * K))) := by
      apply Finset.sum_le_sum
      intro e _
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbound e) ha) (Real.exp_nonneg _))
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul' (by exact_mod_cast hcard) le_rfl

end TiltedIsing.Impl.RG.Packet3

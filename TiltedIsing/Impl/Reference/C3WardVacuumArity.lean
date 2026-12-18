-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumHistoryMass
import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
import TiltedIsing.Impl.RG.JetKernelOneStepHistoryWickCount
import Mathlib.Tactic

/-! # The occupied tree sum for one absorbed scalar shell -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The integrated determinant and selected line product in one restored
scalar history, using the outgoing cutoff at depth `j`. -/
noncomputable def packet7C3WardVacuumHistoryIntegral
    {n m : ℕ} {f : Fin n → ℕ}
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (j : ℕ) (z : ℂ)
    (S : Finset (ForestPair (Fin n)))
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (H : JetKernelOneStepCompatibleHistories S.toList (fun k => (b k).1) (fun k => (w k).1))
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] : ℂ :=
  let ch (a : Bool) : ℤˣ := if a then 1 else -1
  let C (x : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i k =>
    if χ i = ψ k then
      -packet7C3WardVacuumPosition P c L j z (ch (χ i))
        (x (b i).1 (.inl (b i).2) - x (w k).1 (.inl (w k).2))
    else 0
  ∫ᵛ x, (∫ t in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix S (fun k => (b k).1) (fun k => (w k).1) (C x) t H.val).det) *
    contractionCovarianceProduct (C x) H.val
      ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (K i))]

/-- The scalar histories of one occupied family at a fixed arity sum
with the branching factorial and a degree weight on each incoming
measure. The area is the Haar translation of the root. -/
theorem packet7C3WardVacuumHistory_sum_le
    {n m : ℕ} (f : Fin (n+2) → ℕ)
    (P : GMT20Parameters) (c L : ℝ) [Fact (0 < L)] (hc : 0 < c) (hL : 0 < L)
    (j : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (b w : Fin m → Σ i, Fin (f i)) (χ ψ : Fin m → Bool)
    (hf : ∀ i, Nat.card {l : Fin m ⊕ Fin m // Sum.elim (fun k => (b k).1) (fun k => (w k).1) l = i}
      = f i)
    (K : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (Γ μ A : ℝ) (hΓ : 1 ≤ Γ)
    (hGram : 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j) ≤ Γ)
    (hμ : 0 ≤ μ) (hA : 4 * Real.sqrt Γ ≤ A)
    (hHaar : ∀ w, (∫⁻ y, packet7C3WardVacuumEdgeMass P c L j z w y ∂volume) ≤ ENNReal.ofReal μ) :
    let G := ReferenceUVSquareTorus L
    (∑ S : ↥(wickSpanningTrees (V := Fin (n+2))),
      ∑ H : JetKernelOneStepCompatibleHistories S.val.toList (fun k => (b k).1) (fun k => (w k).1),
        ‖packet7C3WardVacuumHistoryIntegral P c L j z S.val b w χ ψ H K‖ₑ) ≤
      ((volume : Measure G) Set.univ * ∏ i, (K i).variation Set.univ) *
        ENNReal.ofReal ((n.factorial : ℝ) / (2 : ℝ)^(n+2) * (μ/Γ)^(n+1) * A^(∑ i, f i)) := by
  classical
  intro G
  let s := wickSpanningTrees (V := Fin (n+2))
  let bv (k : Fin m) := (b k).1
  let wv (k : Fin m) := (w k).1
  have hm : ∑ i, f i = 2*m := by
    simp_rw [← hf]
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv (Sum.elim bv wv))]
    simp [Nat.card_eq_fintype_card, two_mul]
  let D := (volume : Measure G) Set.univ * ∏ i, (K i).variation Set.univ
  let Y := ENNReal.ofReal Γ^(m-(n+1)) * ENNReal.ofReal μ^(n+1)
  have hd := P.sqrtDisc_pos
  have hγ : 0 ≤ 2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j) := by positivity
  have H (S : s) (h : JetKernelOneStepCompatibleHistories S.val.toList bv wv) :
      ‖packet7C3WardVacuumHistoryIntegral P c L j z S.val b w χ ψ h K‖ₑ ≤ D * Y := by
    have hlength : S.val.toList.length = n+1 := by
      have h := wickSpanningTrees_card S.property
      rw [Fintype.card_fin] at h
      rw [Finset.length_toList]
      omega
    have hB := packet7C3WardVacuumHistory_integral_le P c L hc hL j z hz 0 S.val S.property b w χ ψ h K
    dsimp only at hB
    unfold packet7C3WardVacuumHistoryIntegral
    refine hB.trans ?_
    rw [show m-S.val.toList.length = m-(n+1) by rw [hlength], ENNReal.ofReal_pow hγ]
    have hPower : ENNReal.ofReal (2 * (192*c/(Real.pi^2*P.sqrtDisc)/2^j))^(m-(n+1)) ≤
        ENNReal.ofReal Γ^(m-(n+1)) := pow_le_pow_left' (ENNReal.ofReal_le_ofReal hGram) _
    have hEdges : (∏ k : Fin S.val.toList.length,
        ∫⁻ y, packet7C3WardVacuumEdgeMass P c L j z
          (if χ (jetKernelOneStepHistoryBlackEmbedding h.val k) then 1 else -1) y ∂volume) ≤
        ENNReal.ofReal μ^(n+1) := by
      calc
        _ ≤ ∏ _ : Fin S.val.toList.length, ENNReal.ofReal μ :=
          Finset.prod_le_prod fun k _ => hHaar _
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hlength]
    refine (mul_le_mul' (mul_le_mul' hPower le_rfl) (mul_le_mul' le_rfl hEdges)).trans_eq ?_
    dsimp only [D, Y]
    ac_rfl
  have hCount : (∑ S : s, Fintype.card (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) ≤
      Nat.card (JetKernelOneStepAssignedWickTrees f) := by
    have h := jetKernelOneStep_wick_histories_sum_le_assigned bv wv
    have he : (fun i => Nat.card {l : Fin m ⊕ Fin m // Sum.elim bv wv l = i}) = f := funext hf
    rw [he] at h
    rw [← Finset.sum_coe_sort] at h
    simpa only [s, JetKernelOneStepCompatibleHistories, Fintype.card_coe] using h
  have hreserve := referenceUV_torusRetainedSubsetBudget_sum_degree_le
    (by omega : 2 ≤ n+2) f {0} Γ μ 0 A hΓ hμ le_rfl (by simpa only [zero_add] using hA)
  have hbudget : referenceUV_torusRetainedSubsetBudget f 0 Γ (ENNReal.ofReal μ) ≤
      ENNReal.ofReal ((n.factorial : ℝ) / (2 : ℝ)^(n+2) * (μ/Γ)^(n+1) * A^(∑ i, f i)) := by
    simpa only [Finset.sum_singleton, pow_zero, ENNReal.ofReal_one, one_mul,
      Nat.add_sub_cancel, show n+2-1 = n+1 by omega] using hreserve
  have he : referenceUV_torusRetainedSubsetBudget f 0 Γ (ENNReal.ofReal μ) =
      (Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) * Y := by
    unfold referenceUV_torusRetainedSubsetBudget
    have hs (x : ∀ i, Finset (Fin (f i))) : (∑ i, (x i).card) = 0 ↔ x = fun _ => ∅ := by
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      simp only [Finset.mem_univ, true_implies, Finset.card_eq_zero]
      exact ⟨funext, fun hx i => congrFun hx i⟩
    have hfilter : ((Finset.univ : Finset (∀ i, Finset (Fin (f i)))).filter
        (fun x => (∑ i, (x i).card) = 0)) = {fun _ => ∅} := by
      ext x
      simp [hs]
    simp only [hfilter, Finset.sum_singleton, Finset.card_empty, Nat.sub_zero,
      hm, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    rw [show n+2-1 = n+1 by omega, ENNReal.ofReal_pow (by linarith : 0 ≤ Γ)]
    dsimp only [Y]
    ac_rfl
  change (∑ S : s, ∑ h : JetKernelOneStepCompatibleHistories S.val.toList bv wv,
    ‖packet7C3WardVacuumHistoryIntegral P c L j z S.val b w χ ψ h K‖ₑ) ≤ _
  calc
    _ ≤ ∑ S : s, ∑ _h : JetKernelOneStepCompatibleHistories S.val.toList bv wv, D * Y :=
      Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun h _ => H S h
    _ = D * ((↑(∑ S : s, Fintype.card
        (JetKernelOneStepCompatibleHistories S.val.toList bv wv)) : ℝ≥0∞) * Y) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by ac_rfl
    _ ≤ D * ((Nat.card (JetKernelOneStepAssignedWickTrees f) : ℝ≥0∞) * Y) :=
      mul_le_mul' le_rfl (mul_le_mul' (by exact_mod_cast hCount) le_rfl)
    _ ≤ _ := mul_le_mul' le_rfl (he ▸ hbudget)

end TiltedIsing.Impl.Reference

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYPhysical
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
import all TiltedIsing.Impl.RG.MarkedBudgetNativeRunYEndpointMass
import Mathlib.Tactic

/-! # The zero-source slice of the corrected Route B endpoint -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal Classical BigOperators

local instance routeBEndpointFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem ordinarySpatialWeight_le {n : ℕ} (hn : 0 < n) {s κ a : ℝ}
    (hs : 0 < s) (hκ : 0 ≤ κ) (ha : 12 * κ * Real.sqrt s ≤ a)
    (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let S := Finset.univ.image (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i))
    Real.exp (κ * wickSpatialLength (wickSpatialSites s x)) ≤
      Real.exp (a * anchoredTreeLength S) := by
  intro S
  have hCover : ∀ i, ∃ v ∈ S, v.2 = -x i :=
    fun i => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), rfl⟩
  have hTree := packet8YTree_le_of_cover hn hs x S hCover
  have hLength := (wickSpatialLength_sites_le_endpointLength hn s hs.le x).trans hTree
  have hNonneg : 0 ≤ anchoredTreeLength S :=
    anchoredTreeLength_nonneg_of_mem_marked (hCover ⟨0, hn⟩).choose_spec.1
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ κ * (12 * (Real.sqrt s * anchoredTreeLength S)) :=
      mul_le_mul_of_nonneg_left hLength hκ
    _ = (12 * κ * Real.sqrt s) * anchoredTreeLength S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ha hNonneg

private noncomputable def ordinaryRootWeight {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (a c : P188.Pos) (u : Fin 4) (n : ℕ) (z : Fin n → JetLeg × Pt) : ℝ≥0∞ :=
  let S := Finset.univ.image (initialEndpoint_originalTuple (fun i => (z i).1.1) (fun i => -(z i).2))
  if (u, (0,0)) ∈ S then
    ENNReal.ofReal (‖V.value n (fun i => (z i).1) (fun i => (z i).2)‖ *
      c.val^n / n.factorial * Real.exp (a.val * anchoredTreeLength S)) else 0

private theorem ordinaryRootSum_le_mass
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : P188.Pos) (u : Fin 4) :
      (∑' n : ℕ, ∑' z : Fin (n+2) → JetLeg × Pt, ordinaryRootWeight T.compensated a c u (n+2) z) ≤ P188.mass T a c 0 := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + 2)
    (by intro i j h; dsimp at h; omega) (fun n => ∑' z : Fin n → JetLeg × Pt, ordinaryRootWeight T.compensated a c u n z)).trans ?_
  refine le_trans ?_ (le_iSup _ (u, (0,0)))
  refine ENNReal.tsum_le_tsum fun n => ?_
  refine le_trans ?_ (ENNReal.le_tsum (0 : ℕ))
  refine ENNReal.tsum_le_tsum fun z => ?_
  let e : Fin 0 → CoefficientRgEdge := Fin.elim0
  refine le_trans ?_ (ENNReal.le_tsum e)
  by_cases hn : n = 0
  · subst n
    simp [ordinaryRootWeight]
  · have he : List.ofFn e = [] := List.ofFn_zero
    have hCounts : P188.counts e = 0 := by simp [P188.counts]
    simp only [ordinaryRootWeight, hCounts, firstBulkSourceMarkedSupport_zero, hn, ite_false,
      he, T.correctedSource_nil, pow_zero, mul_one]
    exact le_rfl

private theorem ordinaryTerm_le {p : Fin 2 → ℝ × ℝ} (V : JetKernel p)
    (a c : P188.Pos) {κ b s : ℝ} (hκ : 0 ≤ κ) (hb₀ : 0 ≤ b) (hs : 0 < s)
    (hs₁ : s ≤ 1) (ha : 12 * κ * Real.sqrt s ≤ a.val) (hc : b * Real.sqrt s ≤ c.val)
    (n : ℕ) (α : Fin (n+2) → JetLeg) (x : RGAnchoredPositionTuple (n+1)) :
      ENNReal.ofReal (b ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
        (Nat.factorial (n + 2) : ENNReal)⁻¹ *
        (ENNReal.ofReal (s ^ jetWordOrder α *
          Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) *
          ‖V.value (n+2) α x.val‖ₑ) ≤
    ENNReal.ofReal ((s^2)⁻¹) * ∑ u : Fin 4, ordinaryRootWeight V a c u (n+2) (fun i => (α i, x.val i)) := by
  let S := Finset.univ.image (initialEndpoint_originalTuple
    (fun i => (α i).1) (fun i => -x.val i))
  let u := initialEndpoint_originalColor (α 0).1
  have hu : (u, (0,0)) ∈ S := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_univ _, by simp [initialEndpoint_originalTuple, u, x.property]⟩
  refine le_trans ?_ (mul_le_mul' (le_refl (ENNReal.ofReal ((s^2)⁻¹))) (Finset.single_le_sum (fun i _ => bot_le)
    (Finset.mem_univ u)))
  rw [show (n + 2 : ℝ) = ((n+2 : ℕ) : ℝ) by push_cast; rfl]
  have hPower : s ^ (((n+2 : ℕ) : ℝ) / 2 - 2) =
      (Real.sqrt s)^(n+2) * (s^2)⁻¹ := by
    have hExp : ((n+2 : ℕ) : ℝ) / 2 = (1/2) * ((n+2 : ℕ) : ℝ) := by ring
    calc
      _ = s ^ (((n+2 : ℕ) : ℝ) / 2) / s ^ (2 : ℝ) := Real.rpow_sub hs _ _
      _ = (Real.sqrt s)^(n+2) / s ^ (2 : ℕ) := by
        rw [hExp, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, Real.rpow_two]
      _ = _ := div_eq_mul_inv _ _
  rw [hPower]
  have hFact : (0 : ℝ) < ((n+2).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  dsimp only [S] at hu
  simp only [ordinaryRootWeight, ite_eq_left hu, ← ofReal_norm, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hFact]
  repeat' rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hWeight := ordinarySpatialWeight_le (by omega : 0 < n+2) hs hκ ha α x.val
  calc
    _ = (s^2)⁻¹ * (‖V.value (n+2) α x.val‖ *
        (b * Real.sqrt s)^(n+2) / (n+2).factorial *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) * s ^ jetWordOrder α := by
      rw [mul_pow]
      ring
    _ ≤ (s^2)⁻¹ * (‖V.value (n+2) α x.val‖ *
        (b * Real.sqrt s)^(n+2) / (n+2).factorial *
        Real.exp (κ * wickSpatialLength (wickSpatialSites s x.val))) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.le hs₁)
    _ ≤ _ := by
      have hc₀ : 0 ≤ c.val := c.property.le
      gcongr

/-- The empty source word of the corrected mass controls the ordinary
endpoint at the same spatial and degree prices as the positive source
endpoint. The finite root sum uses the original field label at the first
position. -/
theorem packet8RouteBPhysical_ordinaryEndpoint_le_of_corrected
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {a c K : P188.Pos} {r : ℝ≥0} (hCorr : P188.Corrected T a c K r)
    {κ b : ℝ} (hκ : 0 ≤ κ) (hb₀ : 0 ≤ b) :
    let s := infraredScale T.native.shell 0
    s ≤ 1 → 12 * κ * Real.sqrt s ≤ a.val → b * Real.sqrt s ≤ c.val →
    wickJoinedNormAt (packet8NativeRunYPhysical T).ordinary κ b s ≤
      ENNReal.ofReal (4 * (s ^ 2)⁻¹ * K.val * d) := by
  intro s hs₁ ha hc
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  change wickJoinedNormAt T.compensated κ b s ≤ _
  unfold wickJoinedNormAt
  let Q := ENNReal.ofReal ((s ^ 2)⁻¹)
  simp only [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' n : ℕ, ∑' α : Fin (n+2) → JetLeg, ∑' x : RGAnchoredPositionTuple (n+1),
        Q * ∑ u : Fin 4, ordinaryRootWeight T.compensated a c u (n+2) (fun i => (α i, x.val i)) :=
      ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun α =>
        ENNReal.tsum_le_tsum fun x => ordinaryTerm_le T.compensated a c hκ hb₀ hs hs₁ ha hc n α x
    _ ≤ Q * ∑ u : Fin 4, P188.mass T a c 0 := by
      simp only [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
      gcongr with u _
      refine le_trans ?_ (ordinaryRootSum_le_mass T a c u)
      refine ENNReal.tsum_le_tsum fun n => ?_
      let E := Equiv.arrowProdEquivProdArrow (Fin (n+2)) (fun _ => JetLeg) (fun _ => Pt)
      rw [← E.symm.tsum_eq, ENNReal.tsum_prod']
      exact ENNReal.tsum_le_tsum fun α =>
        ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun x : Fin (n+2) → Pt => ordinaryRootWeight T.compensated a c u (n+2) (fun i => (α i, x i)))
    _ ≤ ENNReal.ofReal (4 * (s ^ 2)⁻¹ * K.val * d) := by
      have h : P188.mass T a c 0 ≤ ENNReal.ofReal (K.val * d) := by
        simpa only [NNReal.coe_zero, add_zero] using hCorr.1 0 bot_le
      refine (mul_le_mul' (le_refl Q) (Finset.sum_le_sum fun _ _ => h)).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [Q]
      rw [← ENNReal.ofReal_natCast, Nat.cast_ofNat, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 : ℝ)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (s^2)⁻¹)]
      congr 1
      ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVAllocatedPrice
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin

/-! # Selected-line and degree summation on the original allocated UV tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- The finite sum on the original tree, colour and deletion histories
for a fixed source allocation, with every outgoing degree charged at
price `t`. The two factorials are outside that finite sum. -/
theorem physicalT3_uvSourcedTuple_mass_le_of_patchPrices
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card X[T])) (Fin (Fintype.card X[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin m → E) (owner : Fin m → Fin (k+1))
    (P : Fin (k+1) → TorusFirstTreesInput T J[T,E])
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    {η M a t α : ℝ} (hη : 0 < η) (ha : 0 < a) (ha₁ : a ≤ 1) (ht : 0 ≤ t)
    (hdet : ∀ p tag, vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag p ≠ 0 →
      ‖((chart p tag).patchMatrix cut.cutoff.weights y).det‖ ≠ 0)
    (hpatch : ∀ h : UVNativeTupleHistory P, uvPrincipalAllocatedPatchPrice (E := E) C
      chart cut.cutoff.weights y η M (h.assign (n := 1) (fun _ => 0))) :
    let K := 4 * Real.exp 4
    let A (p : TorusFirstTreesInput T J[T,E]) :=
      (if p.isRight then a else 1) * uvUnaryTorusPatchActivity Q hT cut.cutoff.weights y η M chart p
    let activity (p : TorusFirstTreesInput T J[T,E]) :=
      ENNReal.ofReal (Real.exp ((t*K) * ((physicalTorusOuterWords
        (fun _ : Fin 1 => p) 0).length : ℝ))) * ENNReal.ofReal (A p)
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    let mass (h : UVNativeTupleHistory P) := h.selectedReserve α *
      (a^m * ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e
        (h.assign (n := 1) (fun _ => 0)) owner‖)
    (∑ h : UVNativeTupleHistory P, ENNReal.ofReal (t^h.degree) * ENNReal.ofReal (mass h)) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport activity line P /
        ((k+1).factorial : ℝ≥0∞) / (m.factorial : ℝ≥0∞) := by
  intro K A activity line mass
  let j : ℝ := (k+1).factorial
  let n : ℝ := m.factorial
  have hj : 0 < j := by dsimp [j]; positivity
  have hn : 0 < n := by dsimp [n]; positivity
  have hK : 1 ≤ K := by dsimp [K]; nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hA (i : Fin (k+1)) : 0 ≤ A (P i) := by
    refine mul_nonneg ?_ ?_
    · split <;> positivity
    · unfold uvUnaryTorusPatchActivity
      refine Finset.sum_nonneg fun tag _ => ?_
      have hcoeff : 0 ≤ vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights y tag (P i) := by
        cases P i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
      positivity
  let U (h : UVNativeTupleHistory P) := ENNReal.ofReal (mass h * j * n)
  have hU (h : UVNativeTupleHistory P) :
      U h ≤ h.selectedMass α C * (ENNReal.ofReal (K^(h.degree/2 + k)) * ∏ i, ENNReal.ofReal (A (P i))) := by
    let H := h.assign (n := 1) (fun _ => 0)
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let v := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    let ell := ‖contractionCovarianceProduct (C.submatrix b v) h.2.2.val‖
    have hp : a^m * ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C e H owner‖ ≤
        (n⁻¹ * j⁻¹ * ell) * (K^(h.degree/2 + k) * ∏ i, A (P i)) :=
      physicalT3_uvSourcedAllocatedBBF_norm_le_of_patchPrice Q hT cut y C e H owner
        chart hη ha ha₁ hdet (hpatch h)
    have hr := UVNativeTupleHistory.selectedReserve_nonneg α h
    have hm : 0 ≤ mass h := mul_nonneg hr (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _))
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hr) hj.le) hn.le
    have hx : (h.selectedReserve α * ((n⁻¹ * j⁻¹ * ell) *
        (K^(h.degree/2 + k) * ∏ i, A (P i)))) * j * n =
        (h.selectedReserve α * ell) * (K^(h.degree/2 + k) * ∏ i, A (P i)) := by
      field_simp [hn.ne', hj.ne']
    rw [hx] at hb
    rw [UVNativeTupleHistory.selectedMass_eq α h C,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hA i),
      ← ENNReal.ofReal_mul (pow_nonneg (le_trans zero_le_one hK) _),
      ← ENNReal.ofReal_mul (mul_nonneg hr (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hb
  have hSum := UVNativeTupleHistory.mass_sum_le_of_historyBounds α C U (fun p => ENNReal.ofReal (A p)) ht hK hU
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), mul_right_comm]
  refine le_trans ?_ hSum
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro h _
  have hm : 0 ≤ mass h := mul_nonneg (UVNativeTupleHistory.selectedReserve_nonneg α h)
    (mul_nonneg (pow_nonneg ha.le _) (norm_nonneg _))
  have he : U h = ENNReal.ofReal (mass h) * ((k+1).factorial : ℝ≥0∞) * (m.factorial : ℝ≥0∞) := by
    change ENNReal.ofReal (mass h * j * n) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hm hj.le), ENNReal.ofReal_mul hm]
    simp only [j, n, ENNReal.ofReal_natCast]
  rw [he]
  exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3

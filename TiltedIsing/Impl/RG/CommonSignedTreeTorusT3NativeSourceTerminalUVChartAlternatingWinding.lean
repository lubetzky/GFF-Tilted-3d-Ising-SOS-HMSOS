-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartRegularFibreSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartFibre
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarSeriesCutoff
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAlternatingSeed
import Mathlib.Tactic

/-! # Assemble the alternating shell-zero winding bound -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Add the exceptional torus and omitted planar histories to the alternating
regular comparison. The unprojected tail masses pay for the projected tails
by contractivity, before the source-disc sum and the common half carry. -/
theorem physicalT3_uvSmoothAlternatingChartSeed_sub_bare_of_regularWordSums
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord)
    {E : Finset CoefficientRgEdge} {κ ρ s c R Bₑ Bₚ Bᵣ C BT BP σ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hc : 0 ≤ c) (hR : 0 < R)
    (hBₑ : 0 ≤ Bₑ) (hBₚ : 0 ≤ Bₚ) (hBᵣ : 0 ≤ Bᵣ) (hC : 0 ≤ C) (hσ : 0 ≤ σ)
    (hRadius : (E.card : ℝ) * R * C ≤ 1/2)
    (hRate : c * Real.sqrt ((T.scale : ℝ) * s) ≤
      σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ))
    {A : CoefficientRgFiniteSource E} (hA : ‖A‖ ≤ R) :
    let Γ := torusFirstStepModePeriodLattice T
    let src := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let I (m : ℕ) (w : Fin (m+1) → E) := PhysicalT3UVChartFibre T w
    let J (m : ℕ) (w : Fin (m+1) → E) :=
      Σ (k : ℕ) (owner : Fin (m+1) → Fin (k+1)) (u : VacuumPlanarTuple T (Subtype.val ∘ w) owner),
        {h : UVPlaneFastTupleHistory u.val.1 // 2 ≤ h.degree}
    let torus (i : PhysicalT3RootedSourceIndex E I) :=
      physicalT3_uvSmoothChartRow D β ξ hT G S O cut r o i.2.1 κ ρ s hρ hs i.2.2
    let plane (i : PhysicalT3RootedSourceIndex E J) :=
      physicalFieldBarePlanarSmoothChart D β ξ cut.cutoff.weights G S O (Subtype.val ∘ i.2.1)
        i.2.2.2.1 i.2.2.2.2.1 i.2.2.2.2.2.val (Nat.sub_add_cancel i.2.2.2.2.2.property)
        src κ ρ s hρ hs
    let RT {m w} (i : I m w) := VacuumRegularInputs D i.2.2.1.val
    let RP {m w} (j : J m w) := VacuumPlanarTupleRegular D j.2.2.1
    let reserve {m w} (j : J m w) := ∏ v, Real.exp (σ * (j.2.2.1.val.1 v).edges.card)
    let gain := Real.exp (-c * Real.sqrt ((T.scale : ℝ) * s))
    let alt := sourcedJetChartAlternating Γ src 2 κ ρ s hρ hs
    PhysicalT3RootedSourceBudget R BT torus →
    PhysicalT3RootedSourceBudget R BP plane →
    (∀ m w (V : Finset {i : I m w // ¬RT i}),
      (∑ i ∈ V, ‖torus ⟨m,w,i.val⟩‖) ≤ Bₑ * gain * C^(m+1)) →
    (∀ m w, Summable (fun j : J m w => reserve j * ‖plane ⟨m,w,j⟩‖) ∧
      (∑' j : J m w, reserve j * ‖plane ⟨m,w,j⟩‖) ≤ Bₚ * C^(m+1)) →
    (∀ m w, ‖(∑' i : {i : I m w // RT i}, alt (torus ⟨m,w,i.val⟩)) -
      (∑' j : {j : J m w // RP j}, alt (plane ⟨m,w,j.val⟩))‖ ≤ Bᵣ * gain * C^(m+1)) →
    let carry := sourcedJetHalfCarry Γ src 2 κ ρ s hκ hρ hs
    let restart := sourcedJetChartAlternating Γ src 2 κ ρ (s/2) hρ (half_pos hs)
    ‖restart (carry (∑' i, physicalT3RootedSourceTerm torus A i)) -
      restart (carry (∑' j, physicalT3RootedSourceTerm plane A j))‖ ≤
        2 * (Bₑ + Bₚ + Bᵣ) * Real.exp (-c * Real.sqrt ((T.scale : ℝ) * (s/2))) := by
  classical
  intro Γ src I J torus plane RT RP reserve gain alt hTorus hPlane hE hP hReg carry restart
  rw [show restart (carry (∑' i, physicalT3RootedSourceTerm torus A i)) =
      carry (alt (∑' i, physicalT3RootedSourceTerm torus A i)) from
    (sourcedJetHalfCarry_alternating Γ src 2 κ ρ s hκ hρ hs _).symm,
    show restart (carry (∑' j, physicalT3RootedSourceTerm plane A j)) =
      carry (alt (∑' j, physicalT3RootedSourceTerm plane A j)) from
    (sourcedJetHalfCarry_alternating Γ src 2 κ ρ s hκ hρ hs _).symm]
  apply physicalT3_uvAlternatingChartSeed_sub_norm_of_wordSums Γ src (Nat.cast_nonneg _) hκ hρ
    hs hc hR.le (by positivity) hC hRadius torus plane hTorus hPlane _ hA
  intro m w
  let U := RT (m := m) (w := w)
  let V := RP (m := m) (w := w)
  let t (i : I m w) := alt (torus ⟨m,w,i⟩)
  let p (j : J m w) := alt (plane ⟨m,w,j⟩)
  have hAlt (v : SourcedJetChart Γ) : ‖alt v‖ ≤ ‖v‖ := by
    let L := sourcedJetChartAlternatingCLM Γ src κ ρ s hρ hs
    have h := sourcedJetChartAlternating_sub_norm_le Γ src 2 κ ρ s hρ hs v 0
    change ‖L v - L 0‖ ≤ ‖v - 0‖ at h
    rw [map_zero, sub_zero, sub_zero] at h
    change ‖L v‖ ≤ ‖v‖
    exact h
  have hExc (K : Finset {i : I m w // ¬U i}) :
      (∑ i ∈ K, ‖t i.val‖) ≤ Bₑ * gain * C^(m+1) :=
    (Finset.sum_le_sum fun i _ => hAlt (torus ⟨m,w,i.val⟩)).trans (hE m w K)
  have hWeighted : Summable (fun j : J m w => reserve j * ‖p j‖) ∧
      (∑' j : J m w, reserve j * ‖p j‖) ≤ Bₚ * C^(m+1) := by
    have hLe (j : J m w) : reserve j * ‖p j‖ ≤ reserve j * ‖plane ⟨m,w,j⟩‖ :=
      mul_le_mul_of_nonneg_left (hAlt _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
    have hSum := (hP m w).1.of_nonneg_of_le
      (fun j => mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (norm_nonneg _)) hLe
    exact ⟨hSum, (hSum.tsum_le_tsum hLe (hP m w).1).trans (hP m w).2⟩
  have hTAbs : Summable (fun i => ‖t i‖) := by
    apply summable_of_sum_le (c := BT / R^(m+1)) (fun _ => norm_nonneg _)
    intro K
    apply (le_div_iff₀ (pow_pos hR _)).mpr
    rw [mul_comm, Finset.mul_sum]
    let incl : I m w ↪ PhysicalT3RootedSourceIndex E I :=
      ⟨fun i => ⟨m,w,i⟩, fun _ _ h => by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h⟩
    have h := hTorus (K.map incl)
    rw [Finset.sum_map] at h
    change (∑ i ∈ K, R^(m+1) * ‖torus ⟨m,w,i⟩‖) ≤ BT at h
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAlt (torus ⟨m,w,i⟩)) (pow_nonneg hR.le _)).trans h
  have hExceptional := summable_of_sum_le (c := Bₑ * gain * C^(m+1))
    (fun i : {i : I m w // ¬ U i} => norm_nonneg (t i.val)) hExc
  have hExceptionalNorm : ‖∑' i : {i : I m w // ¬ U i}, t i.val‖ ≤ Bₑ * gain * C^(m+1) :=
    (norm_tsum_le_tsum_norm hExceptional).trans (Real.tsum_le_of_sum_le (fun i => norm_nonneg (t i.val)) hExc)
  have hOmit : ‖(∑' j, p j) - ∑' j : {j : J m w // V j}, p j.val‖ ≤ Bₚ * gain * C^(m+1) := by
    have h := physicalT3_uvPlanarChartSeries_sub_regular_norm_le_of_sizeReserve D
      (T := T) (Subtype.val ∘ w) hσ p hWeighted.1 hWeighted.2
    have hExp : Real.exp (-σ * min D.cstar (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)) ≤ gain := by
      apply Real.exp_le_exp.mpr
      linarith only [hRate]
    calc
      _ ≤ gain * (Bₚ * C^(m+1)) :=
        h.trans (mul_le_mul_of_nonneg_right hExp (mul_nonneg hBₚ (pow_nonneg hC _)))
      _ = _ := by ring
  have hSplit := hTAbs.of_norm.tsum_subtype_add_tsum_subtype_compl {i | U i}
  change (∑' i : {i : I m w // U i}, t i.val) + (∑' i : {i : I m w // ¬U i}, t i.val) = ∑' i, t i
    at hSplit
  let tReg := ∑' i : {i : I m w // U i}, t i.val
  let pReg := ∑' j : {j : J m w // V j}, p j.val
  let tExc := ∑' i : {i : I m w // ¬U i}, t i.val
  change ‖(∑' i, t i) - ∑' j, p j‖ ≤ _
  rw [← hSplit]
  change ‖tReg + tExc - ∑' j, p j‖ ≤ _
  rw [show tReg + tExc - ∑' j, p j = (tReg - pReg) + tExc - ((∑' j, p j) - pReg) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (hReg m w) hExceptionalNorm)) hOmit)).trans ?_
  unfold gain
  ring_nf
  exact le_rfl

end TiltedIsing.Impl.RG.Packet3

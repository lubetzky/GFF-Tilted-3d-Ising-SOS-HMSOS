-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredInputs
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedEndpoints

/-! # The measured ordinary input on the common signed lift fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledMixed_gaugedOrdinary_translate
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (θ : AddChar (ℤ × ℤ) ℂ)
    {n : ℕ} (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (b : ℤ × ℤ) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let K (z : Fin n → ℤ × ℤ) := V.value n α z * ∏ j, χ (α j) (z j)
    K (fun j => x j + b) = K x := by
  intro τ χ K
  by_cases h : InfraredBalancedLabels (fun j => (α j).1)
  · exact finiteVolumeBBF_gaugedBulkInput_translate V θ α h x b
  · have hz := V.support n α (fun hs => h hs.2.2)
    simp only [K, hz, zero_mul]

private def sampledMixed_ordinaryAnchorEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (x : Fin n → Q[Γ]) (pivot : Fin n)
    (b : ℤ × ℤ) (hb : (b : Q[Γ]) = x pivot) :
    {z : Fin n → ℤ × ℤ // z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot} ≃
      {z : Fin n → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b} where
  toFun z := ⟨fun j => z.val j + b, fun j => by
    rw [QuotientAddGroup.mk_add, z.property.2 j, hb, sub_add_cancel],
    by change z.val pivot + b = b; rw [z.property.1, zero_add]⟩
  invFun z := ⟨fun j => z.val j - b, by change z.val pivot - b = 0; rw [z.property.2, sub_self], fun j => by
    rw [QuotientAddGroup.mk_sub, z.property.1 j, hb]⟩
  left_inv z := Subtype.ext (funext fun _ => add_sub_cancel_right _ _)
  right_inv z := Subtype.ext (funext fun _ => sub_add_cancel _ _)

/-- The periodized ordinary complete-word coefficient is the signed sum
over its physical lifts with the selected pivot fixed at any lift of the
quotient pivot. The ordinary degree factorial is inside the endpoint,
where it matches the measured polynomial convention. The Fermi phase
cancels the translation character on every supported complete word
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_ordinaryCompleteInput_hasSum_on_lifts
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let phase (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let n := 2 * q.1.val + 2
    let e := Fin.cast (hmsosSampledShell_evenOrdinaryDegree_length q.1).symm
    let α (j : Fin n) := (q.2 (e j)).1
    let x (j : Fin n) := (q.2 (e j)).2
    ∀ (pivot : Fin n) (b : ℤ × ℤ) (_ : (b : Q[Γ]) = x pivot),
    let X := {z : Fin n → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b}
    let row (z : X) := (n.factorial : ℂ)⁻¹ * (V.value n α z.val * ∏ j, χ (α j) (z.val j))
    Summable (fun z => ‖row z‖) ∧ HasSum row
      (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s u 0 (false, q)) := by
  intro τ χ phase hphase u n e α x pivot b hb X row
  let color (j : Fin n) : Bool := decide ((α j).1.val % 2 = 0)
  have hColor : jetKernelOneStepWordColorMask color α := fun j => by
    simp only [color, decide_eq_true_eq]
  let q' := (hmsosSampledShell_evenOrdinaryWordEquiv Γ d q).val
  let C := finiteVolumeBBFSiteWordCoordinates Γ (2 * q.1.val)
  have hCoords : C q'.2 = q.2 ∘ e := (C.apply_symm_apply _)
  have hRead := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u q'
  change hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s u 0 (false, q) =
    (n.factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (2 * q.1.val)
      (fun j => decide (((C q'.2 j).1).1.val % 2 = 0))
      (fun j => (C q'.2 j).1) (fun j => (C q'.2 j).2) at hRead
  rw [hCoords] at hRead
  obtain ⟨hAbs, hSum⟩ := finiteVolumeBBFPhysicalInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV
    (2 * q.1.val) color α x pivot hphase
  let Y := {z : Fin n → ℤ × ℤ // z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot}
  let f (z : Y) := V.value n α z.val * ∏ j, χ (α j) (z.val j)
  have hAbs' : Summable (fun z : Y => ‖f z‖) := by
    simpa only [ite_eq_left hColor] using hAbs
  have hSum' : HasSum f (finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (2 * q.1.val) color α x) := by
    simpa only [ite_eq_left hColor] using hSum
  let E := sampledMixed_ordinaryAnchorEquiv Γ x pivot b hb
  have hRow (z : Y) : row (E z) = (n.factorial : ℂ)⁻¹ * f z :=
    congrArg ((n.factorial : ℂ)⁻¹ * ·) (sampledMixed_gaugedOrdinary_translate V θ α z.val b)
  refine ⟨E.summable_iff.mp ((hAbs'.mul_left ‖(n.factorial : ℂ)⁻¹‖).congr fun z => ?_), ?_⟩
  · rw [Function.comp_apply, hRow]
    exact (norm_mul _ _).symm
  · rw [hRead]
    exact E.hasSum_iff.mp ((hSum'.mul_left (n.factorial : ℂ)⁻¹).congr_fun hRow)

end TiltedIsing.Impl.Transfer

end

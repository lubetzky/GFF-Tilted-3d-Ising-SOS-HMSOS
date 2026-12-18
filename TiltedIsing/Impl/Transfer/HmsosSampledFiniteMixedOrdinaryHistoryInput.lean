-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryLift
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryLift

/-! # Ordinary endpoint lift sums in the complete history coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The anchored signed ordinary lift sum holds directly on the
complete word of any history vertex. The selected root position and
the ordinary factorial agree with the measured coefficient
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_ordinaryHistoryInput_hasSum_on_lifts
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let phase (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let color (j : Fin (n + 2)) : Bool := decide ((α j).1.val % 2 = 0)
    ∀ (pivot : Fin (n + 2)) (b : ℤ × ℤ) (_ : (b : Q[Γ]) = x pivot),
    let X := {z : Fin (n + 2) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b}
    let row (z : X) := (((n + 2).factorial : ℂ)⁻¹ * ∏ j, χ (α j) (z.val j)) * V.value (n + 2) α z.val
    Summable (fun z => ‖row z‖) ∧ HasSum row
      (((n + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u n color α x) := by
  intro τ χ phase hphase u color pivot b hb X row
  have hColor : jetKernelOneStepWordColorMask color α := fun j => by
    simp only [color, decide_eq_true_eq]
  obtain ⟨hAbs, hSum⟩ := finiteVolumeBBFPhysicalInput_hasSum_at_pivot V Γ θ hθ κ ρ s hκ hρ hs hV
    n color α x pivot hphase
  let Y := {z : Fin (n + 2) → ℤ × ℤ // z pivot = 0 ∧ ∀ j, (z j : Q[Γ]) = x j - x pivot}
  let f (z : Y) := V.value (n + 2) α z.val * ∏ j, χ (α j) (z.val j)
  have hAbs' : Summable (fun z : Y => ‖f z‖) := by
    simpa only [ite_eq_left hColor] using hAbs
  have hSum' : HasSum f (finiteVolumeBBFPhysicalInput Γ τ κ ρ s u n color α x) := by
    simpa only [ite_eq_left hColor] using hSum
  let e := sampledMixed_ordinaryAnchorEquiv Γ x pivot b hb
  let factor := ((n + 2).factorial : ℂ)⁻¹
  have hRow (z : Y) : row (e z) = factor * f z := by
    change (factor * ∏ j, χ (α j) (z.val j + b)) *
      V.value (n + 2) α (fun j => z.val j + b) = factor * f z
    rw [mul_assoc, mul_comm (∏ j, χ (α j) (z.val j + b))]
    exact congrArg (factor * ·) (sampledMixed_gaugedOrdinary_translate V θ α z.val b)
  refine ⟨e.summable_iff.mp ((hAbs'.mul_left ‖factor‖).congr fun z => ?_), ?_⟩
  · rw [Function.comp_apply, hRow]
    exact (norm_mul _ _).symm
  · exact e.hasSum_iff.mp ((hSum'.mul_left factor).congr_fun hRow)

/-- The actual measured ordinary coefficient is the same normalized
physical input on the canonical complete word (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeOrdinary_eq_physicalInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (u : FiniteVolumeJetChart Γ)
    {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) :
    let n := 2 * q.1.val + 2
    let e := Fin.cast (hmsosSampledShell_evenOrdinaryDegree_length q.1).symm
    let α (j : Fin n) := (q.2 (e j)).1
    let x (j : Fin n) := (q.2 (e j)).2
    let color (j : Fin n) := decide ((α j).1.val % 2 = 0)
    hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s u 0 (false, q) =
      (n.factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (2 * q.1.val) color α x := by
  intro n e α x color
  let q' := (hmsosSampledShell_evenOrdinaryWordEquiv Γ d q).val
  let C := finiteVolumeBBFSiteWordCoordinates Γ (2 * q.1.val)
  have hCoords : C q'.2 = q.2 ∘ e := C.apply_symm_apply _
  have hRead := finiteVolumeBBFSiteWordCoefficient_eq_physicalInput Γ τ κ ρ s u q'
  change hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s u 0 (false, q) =
    (n.factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u (2 * q.1.val)
      (fun j => decide (((C q'.2 j).1).1.val % 2 = 0))
      (fun j => (C q'.2 j).1) (fun j => (C q'.2 j).2) at hRead
  rw [hCoords] at hRead
  exact hRead

/-- Transport the exact signed lift sum along the recorded equality
between a history word length and its complete input degree. -/
theorem hmsosSampledShell_ordinaryHistoryInput_hasSum_on_lifts_of_length
    {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hV : V.FiniteAt κ ρ s)
    (k n : ℕ) (hn : n = k + 2) (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let phase (k : ℕ) (a : Fin (k + 2) → JetLeg) (j : Fin (k + 1)) :=
      (χ (a j.succ)).compAddMonoidHom Γ.subtype
    ∀ hphase : ∀ k a j γ, ‖phase k a j γ‖ = 1,
    let u := V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hV
    let α' := α ∘ Fin.cast hn.symm
    let x' := x ∘ Fin.cast hn.symm
    let color (j : Fin (k + 2)) : Bool := decide ((α' j).1.val % 2 = 0)
    ∀ (pivot : Fin n) (b : ℤ × ℤ) (_ : (b : Q[Γ]) = x pivot),
    let X := {z : Fin n → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧ z pivot = b}
    let row (z : X) := ((n.factorial : ℂ)⁻¹ * ∏ j, χ (α j) (z.val j)) * V.value n α z.val
    Summable (fun z => ‖row z‖) ∧ HasSum row
      ((n.factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u k color α' x') := by
  subst n
  exact hmsosSampledShell_ordinaryHistoryInput_hasSum_on_lifts V Γ θ hθ hκ hρ hs hV k α x

/-- A packed complete word is unchanged by transport along an equality
of complete lengths. -/
theorem hmsosSampledShell_packedCompleteWord_cast
    {X : Type*} {n k : ℕ} (h : n = k) (hn : 2 ≤ n) (hk : 2 ≤ k) (x : Fin n → X) :
    (⟨⟨n, hn⟩, x⟩ : Σ f : {l : ℕ // 2 ≤ l}, Fin f.val → X) =
      ⟨⟨k, hk⟩, x ∘ Fin.cast h.symm⟩ := by
  subst k
  rfl

end TiltedIsing.Impl.Transfer

end

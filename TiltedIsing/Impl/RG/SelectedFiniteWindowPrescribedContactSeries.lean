-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedConnectedContact
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

/-! # Summing connected contact differences at the prescribed ratio -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Summing the signed connected contact differences costs one common
ordinary activity and one incoming difference. The cuts retain the
ordered tuple factors of the logarithm. -/
theorem selectedPositionPlaneOrdinaryConnectedContactSeries_differenceAtRatio_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ) (z : ℂ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ‖z‖ ≤ 1/4 → ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ {I : Type*} (f : I → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2)),
      (∀ l k, (dirs l k).length ≤ 2) → (∀ l, 0 < f l) →
      ∀ (U V : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (a A : ℝ), 0 < a → a + 4 * Real.sqrt Γ ≤ A →
      let spatial (l : I) (μ : VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂μ.variation
      (∀ l, spatial l (U l) < ⊤) → (∀ l, spatial l (V l) < ⊤) →
      ∀ lab : NativePositionLocalLabel 0,
        lab = .inr nativePositionLocalQuarticColors ∨ nativePositionLocalWordLabels.degree 0 lab = 2 →
      let price (l : I) (μ : VectorMeasure ((Fin (f l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :=
        ENNReal.ofReal (A^(f l) * (Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l)) / R^2) * spatial l μ
      let e (l : I) := max (price l (U l)) (price l (V l))
      let Δ (l : I) := price l (U l - V l)
      ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
      let read (r : ℕ) (p : Fin (r+1) → I) Y
          (K : NativePositionRetainedSubset (f := fun k => f (p k)) (fun k => β (p k))) :=
        let ds (k : Fin (r+1)) := dirs (p k)
        let ν := K.coefficient (nativePositionShellGeometryPAtRatio D j z) 0 ds
          (fun k : Fin 0 => k.elim0) (fun k => Y (p k)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
        nativePositionContactAmplitude (m := 0) (K.trim ds (nativePositionSourceDegree_le 0))
          nativePositionTrimGeometryP K.colors 1 ν lab
      (∑' n : ℕ, ∑' h : I, ∑' p : Fin (n+1) → I, ∑' K,
        ‖read (n+1) (Fin.cons h p) U K - read (n+1) (Fin.cons h p) V K‖ₑ) ≤
        560 * (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹)) *
          ENNReal.ofReal θ * (∑' l, e l) * (∑' l, Δ l) := by
  classical
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ :=
    selectedPositionPlaneConnectedTuple_contactDifferenceAtRatio_le P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j z D R hg hz κ hκ hcap I f β dirs hd hf U V a A ha hA
    spatial hU hV lab hl price e Δ hsmall read
  let C := 14 * (24 * ENNReal.ofReal ((a^4)⁻¹) + 72 * ENNReal.ofReal ((a^2)⁻¹))
  let mass (n : ℕ) (h : I) (p : Fin (n+1) → I) :=
    ∑' K, ‖read (n+1) (Fin.cons h p) U K - read (n+1) (Fin.cons h p) V K‖ₑ
  have hM (n : ℕ) (h : I) (p : Fin (n+1) → I) :
      mass n h p ≤
        4 * (C * e h) * ENNReal.ofReal θ^(n+1) *
          (∑ t : Fin (n+1), ∏ k, if k = t then Δ (p k) else e (p k)) +
        4 * (C * Δ h) * ENNReal.ofReal θ^(n+1) * ∏ k, e (p k) := by
    let r := n+1
    let q : Fin (r+1) → I := Fin.cons h p
    let keep : Fin 0 ≃ Σ _ : Fin (r+1), Fin 0 := Equiv.equivOfIsEmpty _ _
    let factor : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
    have hRead := hTuple i g j z hg hz κ hκ hcap (fun k => β (q k)) (Nat.succ_pos n)
      0 (fun k => dirs (q k)) (fun k l => hd (q k) l) (fun k => hf (q k))
      keep (fun k => U (q k)) (fun k => V (q k)) factor a A ha hA (fun k => hU (q k))
      (fun k => hV (q k)) lab hl
    have hKeep : (keep : Fin 0 → Σ _ : Fin (r+1), Fin 0) = (fun k => k.elim0) := Subsingleton.elim _ _
    simp only [hKeep] at hRead
    change mass n h p ≤ C * ‖factor‖ₑ * ENNReal.ofReal θ^r *
      ∑ t, ∏ k, if k = t then Δ (q k) else e (q k) at hRead
    have hFactor : ‖factor‖ₑ ≤ 4 := by
      refine le_trans ?_ (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      simp only [factor, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le r))
    have hΔ : Δ ∘ q = Fin.cons (Δ h) (Δ ∘ p) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    have he : e ∘ q = Fin.cons (e h) (e ∘ p) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    change _ ≤ C * ‖factor‖ₑ * ENNReal.ofReal θ^r *
      ∑ t, ∏ k, if k = t then (Δ ∘ q) k else (e ∘ q) k at hRead
    rw [hΔ, he, nativeSquareRooted_telescope_split] at hRead
    refine hRead.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hFactor) le_rfl) le_rfl).trans_eq ?_)
    dsimp only [r, Function.comp_apply]
    ring
  have h := (nativeSquareRootedConnected_mass_le_of_tupleRows e Δ e Δ
    (ENNReal.ofReal θ) C hsmall (fun _ _ _ => 0) mass (fun _ _ _ => zero_le) hM).2
  refine h.trans_eq ?_
  dsimp only [C]
  ring

end TiltedIsing.Impl.Reference.Packet7R1

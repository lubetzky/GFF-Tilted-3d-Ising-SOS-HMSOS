-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceProvider
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

private theorem planarVacuumColour_weights_eq
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ)
    {ρ ρ' s cg cg' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hs : 0 < s)
    (hcg : 0 < cg) (hcg' : 0 < cg') {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (degree : Fin (r + 1) → ℕ) (hEven : ∀ i, Even (degree i + 2))
    (col : (i : Fin (r + 1)) → Fin (degree i + 2) → Bool)
    (bulk : Fin (r + 1) → JetKernel p) :
    witnessLastModePlanarVacuumColour D g ρ s cg degree col bulk =
      witnessLastModePlanarVacuumColour D g ρ' s cg' degree col bulk := by
  classical
  let slot := (jetKernelOneStepInputEnum (fun i => degree i + 2)).symm
  let role := firstTreeChoiceRole (fun j => col (slot j).1 (slot j).2) Finset.univ
  let n := firstTreeRoleCount role .external
  let q := firstTreeRoleCount role .fastBlack
  have hn : n = 0 := by
    rw [show n = firstTreeRoleCount role .external from rfl, firstTreeRoleCount,
      Fintype.card_eq_zero_iff]
    refine ⟨fun i => ?_⟩
    have hi := i.property
    change role i.val = .external at hi
    simp only [role, firstTreeChoiceRole, Finset.mem_univ, if_true] at hi
    split at hi <;> contradiction
  by_cases hb : firstTreeRoleCount role .fastWhite = q
  · let σ := firstTreeBalancedRoleEnum role hb
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily (fun i => degree i + 2)) σ
    have hlen (i : Fin (r + 1)) : (a.words i).length = degree i + 2 := by
      simp only [a, firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
        jetKernelOneStepInputWords, List.length_map, List.length_ofFn]
    let pivot (i : Fin (r + 1)) := (finCongr (hlen i).symm) 0
    let X := {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words 0).get (pivot 0))).2 = 0}
    let U (b : ℝ) (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :=
      let e := (finCongr (hlen i)).symm
      let α := l ∘ e
      ((degree i + 2).factorial : ℂ)⁻¹ *
        (((b ^ (degree i + 2) * Real.sqrt s ^ (degree i + 2) : ℝ) : ℂ) *
          (s : ℂ) ^ jetWordOrder α) *
        (if jetKernelOneStepWordColorMask (col i) α then
          (bulk i).value (degree i + 2) α (x ∘ e) else 0)
    let C (b : ℝ) (z : X) := jetKernelOneStepCovariance
      (jetKernelOneStepUnitPairing s b (sourceRGShellPairing D g).value)
      (fun j => z.val (Fin.castAdd n j))
    let f (b c : ℝ) : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((c : ℂ) / (b : ℂ)^2)^q
    have hBranch := hb
    simp only [q, role, slot] at hBranch
    simp only [witnessLastModePlanarVacuumColour, dite_eq_left hBranch]
    change f ρ cg * (∑' z : X, jetKernelOneStepInputProduct a (U ρ) z.val *
      renormalizedVertexCumulant a (C cg z)) =
      f ρ' cg' * (∑' z : X, jetKernelOneStepInputProduct a (U ρ') z.val *
        renormalizedVertexCumulant a (C cg' z))
    simp only [← tsum_mul_left]
    apply tsum_congr
    intro z
    let k : ℂ := (ρ' : ℂ) / (ρ : ℂ)
    let t : ℂ := (cg : ℂ) / (cg' : ℂ)
    have hρ₀ : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    have hρ₁ : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ'.ne'
    have hc₀ : (cg : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcg.ne'
    have hc₁ : (cg' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcg'.ne'
    have hs₀ : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have hRow (i : Fin (r + 1)) (l : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → ℤ × ℤ) :
        U ρ' i l x = k ^ (a.words i).length * U ρ i l x := by
      have hk : k * (ρ : ℂ) = (ρ' : ℂ) := by dsimp only [k]; field_simp
      rw [hlen i]
      simp only [U, Complex.ofReal_mul, Complex.ofReal_pow, ← hk, mul_pow]
      ring
    have hTotal : (∑ i, (a.words i).length) = 2 * q := by
      have h := Fintype.card_congr a.wordSlotsEquiv
      simp only [Fintype.card_sigma, Fintype.card_fin, hn] at h
      omega
    have hInput : jetKernelOneStepInputProduct a (U ρ') z.val =
        (k ^ 2)^q * jetKernelOneStepInputProduct a (U ρ) z.val := by
      simp only [jetKernelOneStepInputProduct, hRow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, hTotal, pow_mul]
    have hMatrix : C cg' z = fun i j => t * (1 : ℂ) * C cg z i j := by
      ext i j
      simp only [C, jetKernelOneStepCovariance, jetKernelOneStepUnitPairing, Complex.ofReal_mul,
        t, mul_one]
      field_simp
    have hCum : renormalizedVertexCumulant a (C cg' z) =
        t^q * renormalizedVertexCumulant a (C cg z) := by
      rw [hMatrix, jetKernelOneStep_cumulant_row_column a
        (fun i => (hlen i).symm ▸ hEven i)]
      simp [q]
    have hFactor : f ρ' cg' * (k ^ 2)^q * t^q = f ρ cg := by
      have hBase : ((cg' : ℂ) / (ρ' : ℂ)^2) * k^2 * t = (cg : ℂ) / (ρ : ℂ)^2 := by
        dsimp only [k, t]
        field_simp
      simp only [f, mul_assoc, ← mul_pow, hBase]
    rw [hInput, hCum, ← hFactor]
    ring
  · simp only [q, role, slot] at hb
    simp only [witnessLastModePlanarVacuumColour, dite_eq_right hb]

/-- The signed bulk vacuum order is independent of the auxiliary field
weight and Gram normalization used to estimate its fully contracted rows. -/
theorem witnessLastMode_planarVacuumOrder_weights_eq
    (D : AdaptedInfraredCutoffData) (g : Fin 2 → ℝ × ℝ → ℂ)
    {ρ ρ' s cg cg' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hs : 0 < s)
    (hcg : 0 < cg) (hcg' : 0 < cg') {p : Fin 2 → ℝ × ℝ} (r : ℕ)
    (bulk : JetKernel p) :
    witnessLastModePlanarVacuumOrder D g ρ s cg r bulk =
      witnessLastModePlanarVacuumOrder D g ρ' s cg' r bulk := by
  unfold witnessLastModePlanarVacuumOrder
  apply tsum_congr
  intro degree
  by_cases hEven : ∀ i, Even (degree i + 2)
  · simp only [witnessLastModePlanarVacuumDegrees, if_pos hEven]
    exact Finset.sum_congr rfl fun col _ =>
      planarVacuumColour_weights_eq D g hρ hρ' hs hcg hcg' degree hEven col (fun _ => bulk)
  · simp only [witnessLastModePlanarVacuumDegrees, if_neg hEven]

/-- The normalization density on a selected native history is independent
of the positive auxiliary weights in its planar regular vacuum series. -/
theorem physicalT3_nativeVacuumDensity_weights_eq
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    (V : JetKernel (movingNativeChart (P.O i y)).shell.p)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i y)) false) j)
    {ρ ρ' cg cg' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hcg : 0 < cg) (hcg' : 0 < cg') :
    physicalT3NativeVacuumDensity F β ξ P i y V u ρ cg =
      physicalT3NativeVacuumDensity F β ξ P i y V u ρ' cg' := by
  let A := movingNativeChart (P.O i y)
  let D := physicalNativeShellChart A
  let g := PhysicalT2BulkHistory.shells A V
  let input := PhysicalT2BulkHistory.input A V
  let radius := infraredScale D.shell
  have h (j k : ℕ) : witnessLastModePlanarVacuumOrder D (g j) ρ (radius j) cg k (input j) =
      witnessLastModePlanarVacuumOrder D (g j) ρ' (radius j) cg' k (input j) :=
    witnessLastMode_planarVacuumOrder_weights_eq D (g j) hρ hρ'
      (div_pos D.shell.dStar.property (pow_pos zero_lt_two j)) hcg hcg' k (input j)
  have hSum : (∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (g j) ρ (radius j) cg k (input j)) =
      ∑' j, ∑' k, witnessLastModePlanarVacuumOrder D (g j) ρ' (radius j) cg' k (input j) :=
    tsum_congr fun j => tsum_congr (h j)
  unfold physicalT3NativeVacuumDensity
  exact congrArg (fun v : ℂ => _ + v + _) hSum

end TiltedIsing.Impl.RG.Packet3

end

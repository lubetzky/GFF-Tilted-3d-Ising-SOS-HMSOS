-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneQuarticSeries
import TiltedIsing.Impl.Reference.PositionQuarticContactPrice
import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # Summability of signed ordinary plane quartic rows -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- A fixed finite ordinary activity bound and the large-period row limits
give joint absolute summability over the plane quartic rows. -/
theorem selectedPositionUndividedRows_quarticContact_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I),
      (∀ n l k, (labels.directions n l k).length ≤ 2) →
      (∀ n (l : I n), Nonempty (Fin (labels.degree n l) ⊕ Fin n.val)) →
      ∀ (U : NativePositionWords labels) [∀ n l, IsFiniteMeasure (U n l).variation] (a A : ℝ),
        0 < a → 0 < A → a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
      let eP (l : I 0) :=
        ENNReal.ofReal (A^(labels.degree 0 l) * (Real.sqrt R)^(labels.degree 0 l) *
          R^(ordinaryJetOrder (labels.directions 0 l)) / R^2) *
        ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 l).variation
      (∑' l, eP l) ≠ ⊤ → ENNReal.ofReal θ * (∑' l, eP l) ≤ 1/2 →
      let Retained (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
        NativePositionRetainedSubset (fun i => labels.degree _ (p i)) (fun i => labels.colors _ (p i))
      let slots (r : ℕ) (p : NativePositionShellTuple I 0 r) :=
        nativePositionRetainedSubsetSlotsEquiv (fun i => labels.even _ (p i))
          (fun i => labels.colors _ (p i))
      Summable (fun y : Σ r, Σ p : NativePositionShellTuple I 0 r, Retained r p =>
        ‖((y.1+1 : ℕ) : ℂ)⁻¹ * nativePositionUndividedRowQuarticContactP
          labels D g j U y.2.1 ((slots y.1 y.2.1).symm y.2.2)‖) := by
  classical
  obtain ⟨θ, Γ, N, κ₁, hθ, hΓ, _, hκ₁, hBudget⟩ :=
    selectedPositionUndividedRows_engineeringBudget P
  obtain ⟨κ₂, hκ₂, hLimit⟩ := selectedPositionUndividedRow_quarticContact_tendsto P
  refine ⟨θ, Γ, min κ₁ κ₂, hθ, hΓ, lt_min hκ₁ hκ₂, ?_⟩
  intro i g j D R hz κ hκ hcap I labels hDirs hSlots U _ a A ha hA h1 h2 h3 eP hfin hsmall Retained slots
  let Rows := Σ r, Σ p : NativePositionShellTuple I 0 r, Retained r p
  let S := {L : ℝ // 0 < L}
  let l : Filter S := comap Subtype.val atTop
  have : l.NeBot := comap_val_atTop_neBot
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hσ := packet7InitialRadius_half_pos D
  have hWord (t : I 0) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U 0 t).variation) < ⊤ := by
    have hl : eP t ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top hfin t
    have hc : ENNReal.ofReal (A^(labels.degree 0 t) * (Real.sqrt R)^(labels.degree 0 t) *
        R^(ordinaryJetOrder (labels.directions 0 t)) / R^2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    refine lt_top_iff_ne_top.mpr fun htop => hl ?_
    change _ * _ = ⊤
    rw [htop, ENNReal.mul_top hc]
  let w (r : ℕ) : ℂ := ((r+1 : ℕ) : ℂ)⁻¹
  let plane (x : Rows) :=
    w x.1 * nativePositionUndividedRowQuarticContactP labels D g j U x.2.1
      ((slots x.1 x.2.1).symm x.2.2)
  let torus (L : S) (x : Rows) :=
    haveI : Fact (0 < packet7InitialRadius D / 2 * L.val) := ⟨mul_pos hσ L.property⟩
    haveI : Fact (0 < R * (packet7InitialRadius D / 2 * L.val)) := ⟨mul_pos hR Fact.out⟩
    w x.1 * nativePositionUndividedRowQuarticContact labels D g j U x.2.1
      ((slots x.1 x.2.1).symm x.2.2) L.val
  let E := ∑' t, eP t
  let Kc : ℝ≥0∞ := 24 * ENNReal.ofReal (a^4)⁻¹ * ENNReal.ofReal (R^2)⁻¹
  let B := Kc * (ENNReal.ofReal (R^2) * (ENNReal.ofReal N * E +
    8 * ENNReal.ofReal θ * E * E))
  have hConv (x : Rows) : Tendsto (fun L => ‖torus L x‖ₑ) l (𝓝 ‖plane x‖ₑ) :=
    ((hLimit i g j hz labels hDirs hSlots U (fun _ _ => inferInstance) κ hκ.le
      (hcap.trans (min_le_right ..)) x.1 x.2.1
      (nativePositionTuple_wordMass_lt_top
        (fun n t => ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U n t).variation) hWord x.2.1)
      ((slots x.1 x.2.1).symm x.2.2)).const_mul (w x.1)).enorm
  have hTorus (L : S) : (∑' x, ‖torus L x‖ₑ) ≤ B := by
    let T := packet7InitialRadius D / 2 * L.val
    have hT : 0 < T := mul_pos hσ L.property
    letI : Fact (0 < T) := ⟨hT⟩
    letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    let eT (t : I 0) :=
      ENNReal.ofReal (A^(labels.degree 0 t) * (Real.sqrt R)^(labels.degree 0 t) *
        R^(ordinaryJetOrder (labels.directions 0 t)) / R^2) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂(U 0 t).variation
    have hE : (∑' t, eT t) ≤ E := ENNReal.tsum_le_tsum fun t => by
      have := hSlots 0 t
      exact mul_le_mul' le_rfl (lintegral_mono fun x =>
        referencePlanar_torusSteinerWeight_le_planar (R*T) κ hκ.le (R • x))
    have hB := hBudget i g j hz L.property κ hκ.le (hcap.trans (min_le_left ..))
      labels hDirs U a A ha.le hA h1 h2 h3 ((mul_le_mul' le_rfl hE).trans hsmall)
    have hRow (x : Rows) : ‖torus L x‖ₑ ≤
        let p := x.2.1
        let k := (slots x.1 p).symm x.2.2
        let K := nativePositionRetainedSubsetOfSlots (fun i => labels.even _ (p i))
          (fun i => labels.colors _ (p i)) k
        Kc * (ENNReal.ofReal ((a * Real.sqrt R)^K.degree *
          R^(ordinaryJetOrder (K.directions fun i => labels.directions _ (p i)))) *
          ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂
            (nativePositionUndividedTupleRow labels D g j L.val U p k).variation) := by
      let p := x.2.1
      let k := (slots x.1 p).symm x.2.2
      let K := nativePositionRetainedSubsetOfSlots (fun i => labels.even _ (p i))
        (fun i => labels.colors _ (p i)) k
      have hw : ‖w x.1‖ₑ ≤ 1 := by
        rw [← ofReal_norm, norm_inv, Complex.norm_natCast]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos x.1))
      rw [show torus L x = w x.1 * nativePositionUndividedRowQuarticContact
        labels D g j U p k L.val from rfl, enorm_mul]
      refine (mul_le_mul' hw (nativePositionQuarticContactT_enorm_le_engineeringMass
        (K.trim (fun i => labels.directions _ (p i)) (by decide)) T κ R a hR hκ ha K.colors
        (nativePositionUndividedTupleRow labels D g j L.val U p k))).trans_eq ?_
      rw [one_mul, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity)]
      dsimp only [Kc]
      ring
    refine (ENNReal.tsum_le_tsum hRow).trans ?_
    have hGroups (r : ℕ) (p : NativePositionShellTuple I 0 r) :
        (∑ K : Retained r p, let k := (slots r p).symm K
          let Q := nativePositionRetainedSubsetOfSlots (fun i => labels.even _ (p i))
            (fun i => labels.colors _ (p i)) k
          ENNReal.ofReal ((a * Real.sqrt R)^Q.degree *
            R^(ordinaryJetOrder (Q.directions fun i => labels.directions _ (p i)))) *
            ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂
              (nativePositionUndividedTupleRow labels D g j L.val U p k).variation) =
          nativePositionUndividedTupleEngineeringMass labels D g j L.val κ a U p := by
      rw [← Equiv.sum_comp (slots r p)]
      simp only [Equiv.symm_apply_apply]
      rfl
    unfold Rows
    simp_rw [ENNReal.tsum_sigma', ENNReal.tsum_mul_left, tsum_fintype, hGroups]
    apply mul_le_mul' le_rfl
    refine hB.trans ?_
    dsimp only [E]
    gcongr
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  have hPlane : (∑' x, ‖plane x‖ₑ) ≤ B := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le fun t => le_of_tendsto (tendsto_finsetSum t fun x _ => hConv x)
      (Eventually.of_forall fun L => (ENNReal.sum_le_tsum t).trans (hTorus L))
  refine ne_top_of_le_ne_top ?_ hPlane
  dsimp only [B, Kc, E]
  finiteness

end TiltedIsing.Impl.Reference.Packet7R1

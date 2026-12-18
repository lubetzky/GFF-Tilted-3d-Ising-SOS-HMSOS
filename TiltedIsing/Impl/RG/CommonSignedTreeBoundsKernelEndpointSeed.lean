-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation

import TiltedIsing.Impl.RG.JetKernelInitialEndpointBound
import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-! # The actual source endpoint at the first Taylor shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem normAt_le_initialMomentNorm {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (κ b s : ℝ) (hs : 0 ≤ s) :
    K.normAt κ b s ≤ K.initialMomentNorm κ b s := by
  unfold JetKernel.normAt JetKernel.initialMomentNorm
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  apply (K.degreeNorm_le_initialMomentMass κ s hs n).trans
  apply mul_le_mul_left
  apply ENNReal.inv_le_inv.mpr
  exact_mod_cast Nat.factorial_le (show n + 1 ≤ n + 2 by omega)

private theorem normAt_transport {p p' : Fin 2 → ℝ × ℝ}
    (hp : p = p') (K : JetKernel p) (κ b s : ℝ) :
    (hp ▸ K : JetKernel p').normAt κ b s = K.normAt κ b s := by
  cases hp
  rfl

/-- The actual endpoint norm pays for both initial Taylor leaves. The
relevant coefficients are read from the same zero-jet embedded endpoint,
so the split adds only a fixed multiple of the endpoint activity. -/
theorem KernelChart.taylorInitialRoots_mass_of_endpoint (D : KernelChart)
    (hT : D.loc = .taylor) (κ : {x : ℝ // 0 < x}) (b : ℝ) (hb : 1 ≤ b) :
    ∃ C > (0 : ℝ), ∀ (ε : ConditionalRGDegreeParameter), b ≤ ε.val⁻¹ →
      ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
        (δ : ℝ), 0 ≤ δ →
        conditionalRGInfraredEndpointNorm ε D.shell.dStar κ W.kernel ≤ ENNReal.ofReal δ →
        let V : JetKernel D.p := hp ▸ W.toJetKernel
        let s := infraredScale D.shell 0
        let r := D.initialRoots V
        (∑' i, (r.term i).normAt κ.val b s) ≤ ENNReal.ofReal (C * δ) := by
  obtain ⟨c, hc, readout⟩ := jetLocalReadout_norm_bound κ.val κ.property
  let m := (6 * b ^ 2 + b ^ 4) * (c * b⁻¹ ^ 2)
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  refine ⟨1 + 2 * m, by linarith, ?_⟩
  intro ε hbε W hp δ hδ hW V s r
  have hsval : s = D.shell.dStar.val := by simp [s, infraredScale]
  have hs : 0 < s := hsval.symm ▸ D.shell.dStar.property
  have hV : V.normAt κ.val b s ≤ ENNReal.ofReal δ := by
    change (hp ▸ W.toJetKernel : JetKernel D.p).normAt κ.val b s ≤ _
    rw [normAt_transport hp, hsval]
    exact (normAt_le_initialMomentNorm _ _ _ _ D.shell.dStar.property.le).trans
      ((W.initialMomentNorm_le_endpointNorm ε D.shell.dStar κ b (by linarith) hbε).trans hW)
  let L := D.embed 0 (V.localReadout s)
  have he : L = JetKernel.localize D.p s (V.localReadout s) := by
    simp [L, KernelChart.embed, hT, s]
  have hL : L.normAt κ.val b s ≤ ENNReal.ofReal (m * δ) := by
    have hloc := JetKernel.localize_normAt_le D.p κ.val b s hs (V.localReadout s)
    have hread := readout D.p V b s hb hs (hV.trans_lt ENNReal.ofReal_lt_top)
    rw [he]
    calc
      _ ≤ _ := hloc
      _ = ENNReal.ofReal (6 * b ^ 2 + b ^ 4) *
          ENNReal.ofReal ((V.localReadout s).magnitude : ℝ) :=
        ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (6 * b ^ 2 + b ^ 4) *
          (ENNReal.ofReal (c * b⁻¹ ^ 2) * ENNReal.ofReal δ) :=
        mul_le_mul_right (hread.trans (mul_le_mul_right hV _)) _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hm]
  have hneg : (L.smul (-1)).normAt κ.val b s = L.normAt κ.val b s := by
    rw [JetKernel.smul_normAt]
    simp
  change (∑' i : Bool, (if i then V.add (L.smul (-1)) else L).normAt κ.val b s) ≤ _
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true, add_comm]
  calc
    _ ≤ L.normAt κ.val b s + (V.normAt κ.val b s + L.normAt κ.val b s) := by
      apply add_le_add_right
      simpa only [hneg] using V.add_normAt_le (L.smul (-1)) κ.val b s hs.le
    _ ≤ ENNReal.ofReal (m * δ) + (ENNReal.ofReal δ + ENNReal.ofReal (m * δ)) :=
      add_le_add hL (add_le_add hV hL)
    _ = _ := by
      rw [← ENNReal.ofReal_add hδ (mul_nonneg hm hδ),
        ← ENNReal.ofReal_add (mul_nonneg hm hδ) (by positivity)]
      congr 1
      ring

private theorem taylorInitialInput_mass (D : KernelChart) (hT : D.loc = .taylor)
    (H : Hist 0) (hz : KernelChart.z H = 0) (r : KernelRoots D.p) (κ b s : ℝ) :
    (∑' i, ((D.rootInput H r).term i).normAt κ b s) =
      ∑' i, (r.term i).normAt κ b s := by
  have hkin : (D.kin 0 0).smul (-1) = JetKernel.zero D.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [KernelChart.kin, KernelChart.embed, hT, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.smul,
      JetKernel.zero]
  have hn (K : JetKernel D.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize]
  have hinput : D.rootInput H r = r.insert (JetKernel.zero D.p) := by
    unfold KernelChart.rootInput
    simp only [hz, hkin, add_zero, ite_true]
    simp only [KernelRoots.map, show JetKernel.normalize (p := D.p) 1 = id from funext hn,
      Function.id_comp]
  rw [hinput, KernelRoots.insert_mass, JetKernel.zero_normAt, zero_add]

/-- The first trimmed initial-remainder mass is bounded by the actual
endpoint budget. The spatial reserve is spent at the fixed Taylor trim,
and the first incoming ratio is one. -/
theorem KernelChart.taylorFirst_initialMass_of_endpoint (D : KernelChart)
    (A : AdaptedInfraredCutoffData) (hT : D.loc = .taylor)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∃ κ₀ > (0 : ℝ), ∀ κ : {x : ℝ // 0 < x}, κ.val ≤ κ₀ →
      ∀ (b c₁ cΓ : ℝ), 1 ≤ b →
      (2 : ℝ)^(-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
      let θ : {x : ℝ // 0 < x} :=
        ⟨Real.sqrt 2 * κ.val, mul_pos (Real.sqrt_pos.2 (by norm_num)) κ.property⟩
      ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
        ∀ (ε : ConditionalRGDegreeParameter), ε.val ≤ ε₀ →
        ∀ (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.p)
          (δ : ℝ), 0 ≤ δ → δ ≤ ε.val →
          conditionalRGInfraredEndpointNorm ε D.shell.dStar θ W.kernel ≤ ENNReal.ofReal δ →
          ∀ (h : ℕ → JetFlowLocalVector × ℂ), (h 0).2 = 0 →
          let H : Hist 0 := fun i => h i.val
          JetKernelTreeShellControl (D.pair H) θ.val (infraredScale D.shell 0) c₁ cΓ →
          let V : JetKernel D.p := hp ▸ W.toJetKernel
          (D.rootFull V h 1).initialMass κ.val b (infraredScale D.shell 1) ≤
            ENNReal.ofReal (C * δ) := by
  obtain ⟨κ₀, hκ₀, htrim⟩ := D.taylorRem_sum_of_mass hT A hS hD
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ b c₁ cΓ hb reserve θ
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨B, hB, hseed⟩ := D.taylorInitialRoots_mass_of_endpoint hT θ b hb
  obtain ⟨T, hT₁, trim⟩ := htrim κ.val κ.property hκ
  let L := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hself : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hL : 0 < L := by dsimp only [L]; positivity
  let E := min b⁻¹ (max 1 ((c₁ / cΓ) * B))⁻¹
  have hmax : 0 < max 1 ((c₁ / cΓ) * B) := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨E, T * (L * B), lt_min (inv_pos.mpr hbpos) (inv_pos.mpr hmax),
    by positivity, ?_⟩
  intro ε hε W hp δ hδ hδε hW h hz H P V
  have hbε : b ≤ ε.val⁻¹ :=
    (le_inv_comm₀ hbpos ε.property.1).mpr (hε.trans (min_le_left _ _))
  let r := D.rootInput H (D.initialRoots V)
  let s := infraredScale D.shell 0
  have hready : (∑' i, (r.term i).normAt θ.val b s) ≤ ENNReal.ofReal (B * δ) := by
    dsimp only [r]
    rw [taylorInitialInput_mass D hT H hz]
    exact hseed ε hbε W hp δ hδ hW
  have hsmall : (c₁ / cΓ) * (B * δ) ≤ 1 := by
    have hδmax := hδε.trans (hε.trans (min_le_right _ _))
    rw [← mul_assoc]
    exact (mul_le_mul (le_max_right _ _) hδmax hδ hmax.le).trans_eq
      (mul_inv_cancel₀ hmax.ne')
  obtain ⟨_, hm⟩ := D.preparedFamilyRootMajorant_of_shellControl H V r P hbpos reserve
    (mul_nonneg hB.le hδ) (D.initialRootInput_tsum V H) hready hsmall
  rw [← infraredScale_succ D.shell 0] at hm
  let O := D.rootOut V h 0
  let s₁ := infraredScale D.shell 1
  have hf : (∑' i, (O.term i).normAt θ.val b s₁) < ⊤ :=
    hm.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨_, _, htrimmed⟩ := trim 0 b hbpos O hf
  let R := O.map (D.rem 1)
  change (R.insert (D.oldLocal (j := 1) (fun i => h i.val))).initialMass κ.val b s₁ ≤ _
  rw [KernelRoots.insert_initialMass, KernelRoots.initialMass]
  calc
    _ ≤ ∑' i, (R.term i).normAt κ.val b s₁ :=
      ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
    _ ≤ ENNReal.ofReal T * ENNReal.ofReal (L * (B * δ)) :=
      htrimmed.trans (mul_le_mul_right hm _)
    _ = _ := by rw [← ENNReal.ofReal_mul (zero_le_one.trans hT₁)]; congr 1; ring

end TiltedIsing.Impl.RG.Packet3

-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesFatRootedBound
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import all TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import Mathlib.Tactic

/-! # Common size and branching caps for the native torus support sum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge
open scoped ENNReal Topology Classical

/-- The thin and pressure-reduced fat envelopes make the rooted interaction
cost small on the same admissible slice. An independent free-source cap
uses three incident orbit edges and makes the full branching ratio at most
one quarter. All caps are chosen before the torus and the twist. -/
theorem vacuumTreeSplit_torusRootedActivity_eventually_of_packetOneEnvelopes
    {Ξ : Type} [TopologicalSpace Ξ] (F : TemperatureIndexedFamily Ξ)
    (K κ v G : ℝ) (hK : 1 ≤ K) (hκ : 0 < κ) (hv : 0 < v) (hgap : 2*v < κ)
    (hG : 0 ≤ G) :
    ∃ d a : ℝ, 0 < d ∧ 0 < a ∧
      (4 * (ENNReal.ofReal G * ENNReal.ofReal d / ENNReal.ofReal v) : ℝ≥0∞) ≤ 1/4 ∧
      ∀ᶠ β : ℝ in atTop, let D := F.slice β
        ∀ hβ : β ∈ D.betaRange, ∃ N₀ : ℕ,
          ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
            (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
            {T : RGTorusShape} (hT : T ∈ D.tori), N₀ ≤ T.scale →
            ∀ {J : Finset (RGTorusEdgeOrbit T)}
              (thin fat : RGTorusPattern T → ℝ≥0∞) (A : TorusFirstTreesInput T J → ℝ≥0∞),
              (∀ P, thin P ≤ ENNReal.ofReal ((K * rgFermionThinRate D β)^(2*rgTorusPatternSize P))) →
              (∀ P, Q.torusFatPart T hT P = 0 → fat P = 0) →
              (∀ P, fat P ≤ ENNReal.ofReal (Real.exp (-κ * rgTorusPatternSize P))) →
              (∀ P, A (.inl P) ≤ thin P + fat P) →
              (∀ e, A (.inr e) ≤ ENNReal.ofReal a) →
              ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
                A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
                else 0) ≤ ENNReal.ofReal d := by
  obtain ⟨C,hC,hthin⟩ := torusFirstTrees_thinRootedSum_expBound_indexed F K v hK hv.le
  obtain ⟨L,hL,hfat⟩ := torusFirstTrees_fatRootedSum_expBound_indexed_of_sizeEnvelope F κ v hκ hv.le hgap
  let d₀ := v / (64 * (G+1))
  let a := d₀ / (3*Real.exp (2*v))
  let b := (κ-2*v)/4
  have hd : 0 < d₀ := by unfold d₀; positivity
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; linarith
  have hden : d₀ * (64 * (G+1)) = v := div_mul_cancel₀ _ (by positivity)
  have hs : 4 * (G * (3*d₀) / v) ≤ 1/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hv).2
    nlinarith only [hden, hd, mul_nonneg hG hd.le]
  have hlim {r : ℝ} (hr : 0 < r) {p : ℝ} (hp : 0 < p) (A : ℝ) :
      Tendsto (fun β : ℝ => A * Real.exp (-r * Real.rpow β p)) atTop (𝓝 0) := by
    change Tendsto (fun β : ℝ => A * Real.exp (-r * β ^ p)) atTop (𝓝 0)
    have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hp).const_mul_atTop hr)
    simpa only [Function.comp_def, neg_mul, mul_zero] using ht.const_mul A
  have ht := (tendsto_order.1 (hlim F.c₀_pos (by norm_num : (0 : ℝ) < 2/5) C)).2 d₀ hd
  have hf := (tendsto_order.1 (hlim (mul_pos hb F.c₀_pos) (by norm_num : (0 : ℝ) < 1/2) L)).2 d₀ hd
  refine ⟨3*d₀,a,by positivity,ha,?_,?_⟩
  · have h := ENNReal.ofReal_le_ofReal hs
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hv, ENNReal.ofReal_mul hG, ENNReal.ofReal_ofNat] at h
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
  filter_upwards [hthin,hfat,ht,hf] with β hthin hfat ht hf
  intro D hβ
  obtain ⟨N₀,hfat⟩ := hfat hβ
  refine ⟨N₀,?_⟩
  intro ξ hξ Q T hT hN J thin fat A ht' hzero hf' hA ha' x
  have htMass := (hthin hβ ξ hξ Q T hT thin ht' x).trans (ENNReal.ofReal_le_ofReal ht.le)
  have hfSmall : L * Real.exp (-b * D.fatSize β) ≤ d₀ := by
    apply le_trans _ hf.le
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply Real.exp_le_exp.mpr
    change -b * D.fatSize β ≤ -(b * F.c₀) * β ^ (1/2 : ℝ)
    rw [← Real.sqrt_eq_rpow]
    have hsize := (mul_le_mul_of_nonneg_right (F.c₀_bound β hβ)
      (Real.sqrt_nonneg β)).trans (D.fatSize_lower β hβ)
    linarith only [mul_le_mul_of_nonneg_left hsize hb.le]
  have hfMass := hfat ξ hξ Q T hT hN fat hzero hf' x
  have hbexp : -(κ - 2*v)/4 = -b := by unfold b; ring
  rw [hbexp] at hfMass
  replace hfMass := hfMass.trans (ENNReal.ofReal_le_ofReal hfSmall)
  have hi : (∑' P : RGTorusPattern T, if x ∈ rgTorusPatternSupport P then
      A (.inl P) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusPatternSupport P)
      else 0) ≤ ENNReal.ofReal d₀ + ENNReal.ofReal d₀ := by
    apply le_trans _ (add_le_add htMass hfMass)
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro P
    split_ifs
    · rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hA P) bot_le
    · simp
  have he : (∑' e : {e // e ∈ J}, if x ∈ rgTorusEdgeOrbitSupport e.val then
      A (.inr e) * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (rgTorusEdgeOrbitSupport e.val)
      else 0) ≤ ENNReal.ofReal d₀ := by
    let z := ENNReal.ofReal (a * Real.exp (2*v))
    calc
      _ ≤ ∑' e : {e // e ∈ J}, if x ∈ rgTorusEdgeOrbitSupport e.val then z else 0 := by
        apply ENNReal.tsum_le_tsum
        intro e
        split_ifs
        · rw [firstTreeExpWeight_ofReal v hv.le, edgeSupport_card, Nat.cast_ofNat, mul_comm v 2]
          apply (mul_le_mul_of_nonneg_right (ha' e) bot_le).trans_eq
          exact (ENNReal.ofReal_mul ha.le).symm
        · rfl
      _ ≤ 3 * z := by
        rw [tsum_fintype, Finset.univ_eq_attach]
        have heq : (∑ e ∈ J.attach, if x ∈ rgTorusEdgeOrbitSupport e.val then z else 0) =
            ∑ e ∈ J, if x ∈ rgTorusEdgeOrbitSupport e then z else 0 :=
          Finset.sum_attach J (fun e : RGTorusEdgeOrbit T => if x ∈ rgTorusEdgeOrbitSupport e then z else 0)
        rw [heq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast torusFirstTrees_freeSource_incident_card J x) bot_le
      _ = _ := by
        rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        unfold a
        field_simp
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  change _ + _ ≤ _
  calc
    _ ≤ (ENNReal.ofReal d₀ + ENNReal.ofReal d₀) + ENNReal.ofReal d₀ := add_le_add hi he
    _ = _ := by
      rw [← ENNReal.ofReal_add hd.le hd.le, ← ENNReal.ofReal_add (by positivity) hd.le]
      congr 1
      ring

end TiltedIsing.Impl.RG.Packet3

